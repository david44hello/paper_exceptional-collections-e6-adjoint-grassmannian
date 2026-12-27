#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# Version 2. Audit the compared statements and their supporting declarations separately.
"""Check the kernel dependencies of both tables of Lean declarations."""

import argparse
import csv
import json
import os
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|extern|implemented_by|csimp|"
    r"debug\.skipKernelTC|Lean\.ofReduceBool|Lean\.trustCompiler)\b|\bdecide\s+\+native\b"
)
CHALLENGE = "RegistryChallenge.lean"
OPEN_GOAL = re.compile(r"^  sorry$", re.MULTILINE)
IDENT = r"[^\W\d][\w']*"
NAME = re.compile(rf"{IDENT}(?:\.{IDENT})*")
REPORT = re.compile(
    rf"^'({NAME.pattern})' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])[ \t]*$",
    re.MULTILINE,
)


def fail_walk(error):
    raise error


def without_open_goals(source, expected):
    """Remove the open goals of the challenge. There must be exactly one for each compared theorem."""
    found = len(OPEN_GOAL.findall(source))
    if found != expected:
        raise ValueError(f"{CHALLENGE}: expected {expected} open goals, found {found}")
    return OPEN_GOAL.sub("", source)


def scan_sources():
    """Scan local Lean files, including comments, strings and hidden files."""
    violations = []
    for folder, dirs, files in os.walk(ROOT, onerror=fail_walk):
        dirs[:] = sorted(d for d in dirs if d not in {".git", ".lake", "versions"})
        for filename in sorted(files):
            if not filename.endswith(".lean"):
                continue
            path = Path(folder) / filename
            rel = path.relative_to(ROOT).as_posix()
            source = path.read_text(encoding="utf-8")
            if rel == CHALLENGE:
                names = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))["theorem_names"]
                source = without_open_goals(source, len(names))
            for match in FORBIDDEN.finditer(source):
                line = source.count("\n", 0, match.start()) + 1
                violations.append(f"{rel}:{line}: {match.group()}")
    if violations:
        raise ValueError("Forbidden Lean source constructs:\n" + "\n".join(violations))


def read_table(path, locations):
    mapped = unmapped = 0
    with path.open(encoding="utf-8-sig", newline="") as stream:
        rows = csv.reader(stream, delimiter="\t", strict=True)
        header = next(rows, [])
        if header.count("lean_declaration") != 1:
            raise ValueError(f"{path.name} must have exactly one lean_declaration column")
        column = header.index("lean_declaration")
        for row in rows:
            if not row:
                continue
            if len(row) != len(header):
                raise ValueError(f"{path.name}:{rows.line_num}: expected {len(header)} fields")
            cell = row[column].strip()
            if not cell:
                unmapped += 1
                continue
            for item in cell.split(";"):
                name = item.strip()
                if not NAME.fullmatch(name):
                    raise ValueError(f"{path.name}:{rows.line_num}: invalid declaration {name!r}")
                locations.setdefault(name, set()).add(f"{path.name}:{rows.line_num}")
            mapped += 1
    if not mapped:
        raise ValueError(f"{path.name} contains no mapped declarations")
    return mapped, unmapped


def read_claims():
    locations = {}
    mapped, unmapped = read_table(ROOT / "CLAIM_MAP.tsv", locations)
    if set(locations) != set(json.loads((ROOT / "comparator.json").read_text())["theorem_names"]):
        raise ValueError("CLAIM_MAP.tsv and comparator.json must name the same targets")
    more, empty = read_table(ROOT / "SUPPORTING_RESULTS.tsv", locations)
    return locations, mapped + more, unmapped + empty


def library_modules():
    sources = sorted((ROOT / "E6Adjoint").rglob("*.lean"))
    if not sources or not (ROOT / "E6Adjoint.lean").is_file():
        raise ValueError("Missing E6Adjoint library sources")
    modules = ["E6Adjoint"]
    for path in sources:
        module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        if not NAME.fullmatch(module):
            raise ValueError(f"Invalid module name for {path.relative_to(ROOT)}")
        modules.append(module)
    return modules


def probe(names):
    modules = library_modules()
    targets = ["+" + module for module in modules]
    subprocess.run(["lake", "--no-cache", "build", *targets], cwd=ROOT, stdout=sys.stderr, check=True)
    query = "".join(f"import {module}\n" for module in modules)
    query += "".join(f"#print axioms {name}\n" for name in names)
    run = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT,
                         input=query, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         encoding="utf-8")
    if run.returncode:
        sys.stderr.write(run.stdout)
        run.check_returncode()
    return parse_reports(names, run.stdout)


def parse_reports(names, output):
    reports = {}
    for match in REPORT.finditer(output):
        name, listing = match.groups()
        if name in reports:
            raise ValueError(f"Duplicate axiom report for {name}")
        axioms = {a.strip() for a in listing.split(",")} if listing else set()
        extra = axioms - PERMITTED
        if extra:
            raise ValueError(f"{name} has unapproved dependencies: {', '.join(sorted(extra))}")
        reports[name] = sorted(axioms)
    expected = set(names)
    if reports.keys() != expected:
        raise ValueError(f"Axiom reports differ from the result tables: missing {sorted(expected - reports.keys())}, "
                         f"unexpected {sorted(reports.keys() - expected)}")
    return reports


def markdown(reports, locations, mapped, unmapped):
    lines = ["# Kernel axiom audit", "",
             f"Lean reported dependencies for {len(reports)} distinct declarations in "
             f"{mapped} mapped rows. {unmapped} rows lack a declaration.", "",
             "The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. "
             "The two tables describe the scope of each statement.", "",
             "| Lean declaration | Table and line | Kernel axioms |", "| --- | --- | --- |"]
    for name, axioms in sorted(reports.items()):
        uses = ", ".join(f"`{a}`" for a in axioms) or "None"
        references = ", ".join(str(n) for n in sorted(locations[name]))
        lines.append(f"| `{name}` | {references} | {uses} |")
    return "\n".join(lines) + "\n"


def self_test():
    names = ["E6Adjoint.demo"]
    probe_text = "'E6Adjoint.demo' depends on axioms: [propext,\n Quot.sound]"
    if parse_reports(names, probe_text) != {names[0]: ["Quot.sound", "propext"]}:
        raise ValueError("Wrapped axiom report failed")
    for broken in ("", probe_text.replace("propext", "sorryAx"), probe_text + "\n" + probe_text):
        try:
            parse_reports(names, broken)
        except ValueError:
            continue
        raise ValueError("Accepted an invalid report")
    goal = "theorem demo : True := by\n  sorry\n"
    if FORBIDDEN.search(without_open_goals(goal, 1)) or not FORBIDDEN.search(without_open_goals(goal + "-- axiom", 1)):
        raise ValueError("Challenge scan failed")
    try:
        without_open_goals(goal + goal, 1)
    except ValueError:
        pass
    else:
        raise ValueError("Accepted an extra open goal")
    print("PASS Axiom report and challenge scan controls.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--scan", action="store_true", help="check sources and claim-map format before building")
    modes.add_argument("--markdown", action="store_true", help="print the verified audit as Markdown")
    modes.add_argument("--test", action="store_true", help="check the report parser and the scan of the challenge")
    args = parser.parse_args()
    if args.test:
        self_test()
        return
    locations, mapped, unmapped = read_claims()
    if args.scan:
        scan_sources()
        print("PASS Source scan and claim-map format.")
        return
    report = markdown(probe(sorted(locations)), locations, mapped, unmapped)
    if args.markdown:
        sys.stdout.write(report)
        return
    print(f"Audited {len(locations)} distinct declarations across {mapped} mapped rows ({unmapped} unmapped).")
    print("PASS All audited declarations use only permitted Lean axioms.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, csv.Error, subprocess.CalledProcessError) as error:
        sys.exit(f"Audit failed: {error}")
