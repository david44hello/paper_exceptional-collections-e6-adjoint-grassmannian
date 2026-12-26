# Kuznetsov and Smirnov's (2021) Conjecture Proved for the E6 Adjoint Variety

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript ([`paper/exceptional_collections_e6_adjoint_grassmannian_v1.pdf`](paper/exceptional_collections_e6_adjoint_grassmannian_v1.pdf), `v1`), public LaTeX source ([`paper/exceptional_collections_e6_adjoint_grassmannian.tex`](paper/exceptional_collections_e6_adjoint_grassmannian.tex)), and Lean 4 partial formalization companion ([`lean/`](lean/)) for *Kuznetsov and Smirnov's (2021) Conjecture Proved for the E6 Adjoint Variety*.

## Summary

For the adjoint homogeneous variety `X = E₆/P₂` of type `E₆` (a Fano variety of dimension `21`, index `11`, and Grothendieck group of rank `72`), we construct a full exceptional collection of `72` equivariant vector bundles — the first on `E₆/P₂` and the first on any simply-laced exceptional adjoint variety. Sixty-six of these bundles form an `Aut(X)`-invariant rectangular Lefschetz collection of length `66` (one six-object block twisted `11` times), and the remaining six objects are rank-`56` bundles. The residual category `R` of this Lefschetz collection is proved equivalent to `D^b(E₆)`, the derived category of representations of a Dynkin quiver of type `E₆`, with polarization `τ_R⁶ ≅ σ*[11]` and Serre functor `S_R¹² ≅ [10]`, proving Conjecture 1.8 of Kuznetsov and Smirnov for type `E₆`. Fullness is established by covering `X` with zero loci of non-degenerate sections of `S^{ω₁}` isomorphic to `F₄/P₁`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/exceptional_collections_e6_adjoint_grassmannian_v1.pdf` | Frozen `v1` manuscript PDF (29 pages) |
| `paper/exceptional_collections_e6_adjoint_grassmannian.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.37.1`) partial formalization (`2` compared main theorems in `RegistryChallenge.lean` / `comparator.json`, `26` mapped rows in `CLAIM_MAP.tsv`, `87` audited declarations, `0` custom axioms) |
| `SHA256SUMS` | SHA-256 checksums for the tracked repository files |

## Lean 4 Verification Scope

Lean 4 source: https://github.com/david44hello/paper_exceptional-collections-e6-adjoint-grassmannian/tree/main/lean

- **Scope (`partial` — `2` compared main theorems `E6Adjoint.Proofs.Section4.theorem_1_1` and `E6Adjoint.Proofs.Section5.theorem_1_2`, `26` mapped rows in `lean/CLAIM_MAP.tsv`, `87/87` audited declarations using only Lean's three standard axioms, `0` custom axioms):** This partial formalization verifies in Lean 4 (`v4.37.1`, Mathlib `v4.37.1`) the combinatorial, representation-theoretic weight, triangulated-category, 352-node Appendix A DAG, derived-mutation, and quiver-equivalence arguments for Theorems 1.1 and 1.2, checked with `lake comparator` and `nanoda 0.4.32` against `lean/RegistryChallenge.lean` and `lean/comparator.json`. All cited external theorems and six paper-specific geometric-pinning steps (Section 2.1 bundle/contact pinning, Propositions 2.1–2.2 monad and exterior-power Postnikov filtrations, Lemma 3.3 critical-twist Schur non-lifting, Proposition 4.1(1)–(2) `F₄/P₁` restriction triangle and Koszul filtrations, Proposition 4.2 relative-BBW Fourier–Mukai filtrations, and Proposition 5.4 Euler-operator surjectivity) enter as explicit typed hypothesis fields in `PrintedInputsThm11` and `PrintedInputsThm12` rather than proved from scheme-level cohomology. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for theorem-by-theorem mappings and scope details.

## How to Verify

From the repository root:

```bash
(cd lean && sha256sum -c FROZEN_STATEMENTS_SHA256SUMS && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`lean/README.md`](lean/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion and repository documentation (`lean/` and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
