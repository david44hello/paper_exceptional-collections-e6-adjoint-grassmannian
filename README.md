# Kuznetsov and Smirnov's (2021) Conjecture Proven for the E6 Adjoint Variety

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/YDGGW.OQGML  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25680587  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25328339

## Abstract

Let X = E_6/P_2 be the adjoint homogeneous variety of type E_6, a Fano variety of dimension 21 and index 11 whose Grothendieck group has rank 72. We construct a full exceptional collection of 72 equivariant vector bundles on X. This is the first full exceptional collection on E_6/P_2, and the first on any simply-laced exceptional adjoint variety. Sixty-six of these bundles form an Aut(X)-invariant rectangular Lefschetz collection: one block of six bundles (the structure sheaf, the rank-22 extension T̃_X of the tangent bundle by O_X, the two rank-6 bundles S^{ω_1}, S^{ω_6}, and their symmetric squares), twisted by O_X(t) for 0 ≤ t ≤ 10. The other six objects are rank-56 bundles. We then prove that the residual category R of this Lefschetz collection is equivalent to D^b(E_6), the derived category of representations of a Dynkin quiver of type E_6. Its induced polarization satisfies τ_R^6 ≅ σ^*[11], where σ is the outer involution, and its Serre functor satisfies S_R^{12} ≅ [10]. This proves Conjecture 1.8 of Kuznetsov and Smirnov for type E_6, the first open exceptional simply-laced case. Fullness is proved by covering X with zero loci of non-degenerate sections of S^{ω_1}, each isomorphic to F_4/P_1, on which Smirnov's full exceptional collection is available.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_exceptional-collections-e6-adjoint-grassmannian/tree/main/lean

**Partial formalization** checked by Lean 4 (`v4.37.1`), `lake comparator`, and `nanoda 0.4.32` (no custom axioms). Both compared statements in `lean/RegistryChallenge.lean` (Theorems 1.1 and 1.2) are conditional (0 unconditional, 2 conditional): their Lean proofs assume cited results and steps of this paper's own proof—including geometric realization of the complexes, functors, and pinning inputs listed in [`lean/README.md`](lean/README.md)—and neither gives an unconditional proof for the adjoint variety. Lean checks the 352 combinatorial rows of Appendix A; the assumed geometric and category-theoretic inputs are not formalized in Lean. See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact scope, assumptions, and verification instructions.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_exceptional-collections-e6-adjoint-grassmannian/

## Contents

- `paper/exceptional_collections_e6_adjoint_grassmannian_v2.pdf`: the paper (v2, 28 pages).
- `paper/exceptional_collections_e6_adjoint_grassmannian_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- New Lean 4 proofs and repository documentation in this revision: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- Earlier public `lean/` material (`96651dc4`) and adapted portions of `lean/E6Adjoint/Foundations/BundleExtension.lean` (`KPOrth` and Stacks Project in Lean / Axiom Math): preserved under the Apache License, Version 2.0; see [`NOTICE`](NOTICE), [`lean/NOTICE`](lean/NOTICE), and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2-lean`** — [`timestamps/v2-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_exceptional-collections-e6-adjoint-grassmannian/blob/main/timestamps/v2-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_exceptional-collections-e6-adjoint-grassmannian/blob/main/timestamps/v2-lean/SHA256SUMS.txt) (73 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 23:58:47 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981910** (`2026-12-28 00:15:05 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_exceptional-collections-e6-adjoint-grassmannian/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_exceptional-collections-e6-adjoint-grassmannian/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 09:35:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981820** (`2026-12-27 09:37:34 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
