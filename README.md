# Kuznetsov and Smirnov's (2021) Conjecture Proved for the E6 Adjoint Variety

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript ([`paper/exceptional_collections_e6_adjoint_grassmannian_v1.pdf`](paper/exceptional_collections_e6_adjoint_grassmannian_v1.pdf), `v1`), public LaTeX source ([`paper/exceptional_collections_e6_adjoint_grassmannian.tex`](paper/exceptional_collections_e6_adjoint_grassmannian.tex)), and Lean 4 formalization companion (`lean/` and `comparator/`) for *Kuznetsov and Smirnov's (2021) Conjecture Proved for the E6 Adjoint Variety*.

## Summary

For the adjoint homogeneous variety `X = E₆/P₂` of type `E₆` (a Fano variety of dimension `21`, index `11`, and Grothendieck group of rank `72`), we construct a full exceptional collection of `72` equivariant vector bundles — the first on `E₆/P₂` and the first on any simply-laced exceptional adjoint variety. Sixty-six of these bundles form an `Aut(X)`-invariant rectangular Lefschetz collection of length `66` (one six-object block twisted `11` times), and the remaining six objects are rank-`56` bundles. The residual category `R` of this Lefschetz collection is proved equivalent to `D^b(E₆)`, the derived category of representations of a Dynkin quiver of type `E₆`, with polarization `τ_R⁶ ≅ σ*[11]` and Serre functor `S_R¹² ≅ [10]`, proving Conjecture 1.8 of Kuznetsov and Smirnov for type `E₆`. Fullness is established by covering `X` with zero loci of non-degenerate sections of `S^{ω₁}` isomorphic to `F₄/P₁`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/exceptional_collections_e6_adjoint_grassmannian_v1.pdf` | Frozen `v1` manuscript PDF (29 pages) |
| `paper/exceptional_collections_e6_adjoint_grassmannian.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`32` mapped declarations across `21` `.lean` files, `0` custom axioms, `0` cited axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`32` mapped declarations across `32` mapped rows of `44` total rows: `31` unconditional + `1` conditional on Lemma 5.2 and Theorem 5.6, `0` custom axioms, `0` cited axioms; `11` rows explicitly not formalized + `1` not counted remain in paper):** The geometric statements of Theorems 1.1 and 1.2 remain outside the formalization; the root-system data, selected Borel–Bott–Weil weight computations, and combinatorial steps of their proofs are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`, with `E6P2.thm_1_2_2_functor_identities` using `propext` only given Lemma 5.2 and Theorem 5.6) and checked with `lake comparator` using `nanoda 0.4.32`. Explicitly outside the formalization are Theorems 1.1 and 1.2, Lemmas 3.2 and 3.3 and Proposition 3.4 as derived-category statements, Propositions 4.1(1)–(2) and 4.2, Theorem 4.3, Lemma 5.2, Proposition 5.4, Theorem 5.5, the Borel–Bott–Weil theorem itself, and the representation-theoretic truth of the tensor rules; Section 6 is not counted. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
