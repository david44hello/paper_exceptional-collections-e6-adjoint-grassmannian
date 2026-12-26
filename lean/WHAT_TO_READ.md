# Proof Guide — Kuznetsov and Smirnov's (2021) Conjecture Proved for the E6 Adjoint Variety

Theorem numbers match version 1 of *Kuznetsov and Smirnov's (2021) Conjecture Proved for the E6 Adjoint Variety*.

## 1. Headline Statements and Proofs
- **Statements:** `E6Adjoint/MainStatements.lean` defines `Theorem_1_1_Statement` and `Theorem_1_2_Statement` on the homogeneous bundles `D.S_bundle`, contact extension `D.tildeTangent`, twist `T`, involution `sigmaStar`, admissibility data `hH, hN, hB0`, and residual functors `tauR, sigmaR, serreR`.
- **Compared challenge/solution pair:** `RegistryChallenge.lean`, `RegistrySolution.lean`, and `comparator.json` expose `E6Adjoint.Proofs.Section4.theorem_1_1` and `E6Adjoint.Proofs.Section5.theorem_1_2` for `lake comparator` (`nanoda`).
- **Sections 3–4 (Theorem 1.1):**
  - `E6Adjoint/Proofs/Section3_Exceptionality.lean`: `lemma_3_1_vanish`, `lemma_3_2_Ttilde_O`, `lemma_3_2_O_Ttilde`, `lemma_3_2_Ttilde_Ttilde`, `lemma_3_2_Ttilde_exceptional`, `lemma_3_3_Ttilde_S1/S6`, `lemma_3_3_S1/S6_Ttilde`, `theorem_1_1_part1`, `C1_exceptional_and_pure`, `Lmin_and_mutated_exceptional`.
  - `E6Adjoint/Proofs/Section4_Fullness.lean`: `dag_352_all_in_T` (strong induction over all 352/352 kernel-verified Appendix A rows), `theorem_1_1_part2`, `theorem_1_1_part3`, `theorem_1_1`.
- **Section 5 (Theorem 1.2):**
  - `E6Adjoint/Combinatorics/Proofs/Section5Helpers.lean`: `prop_3_4_all_T3_bbw`, `lemma_5_1_fromGrT`, `prop_5_4_toGrT`, `prop_5_4_euler_sl6_check`, and `e6PathAlgebra_aut_inner` (pure-algebra proof that every vertex-idempotent-fixing `k`-algebra automorphism of `k Q_{E₆}` is inner).
  - `E6Adjoint/Geometry/Section5Pinning.lean`: `end_biproduct_iso_pathAlgebra_E6` (pure-category-theory proof of `End(⨁ T_col) ≃ₐ[k] PathAlgebra k E6Bipartite`) and `PrintedInputsThm12`.
  - `E6Adjoint/Proofs/Section5_Periodicity.lean`: `lemma_5_1_direct_residual`, `lemma_5_2_tauR_powers`, `theorem_1_2_part1`, `lemma_5_2_serre_inv_obj`, `eq_5_4_C6_full_exceptional`, `prop_5_3_ext_table`, `prop_5_4_adjacent_ext`, `sigmaR_comm_tauR_obj`, `theorem_5_5_periodicity`.
  - `E6Adjoint/Proofs/Section5_ResidualE6.lean`: Serre-duality Yoneda pairing non-degeneracy (`serre_pairing_nonzero`), four explicit derived mutations `(M, Q₂, Q₆, R₄)` producing the strong bipartite `E₆` tilting collection `T_col`, all five exact functor isomorphisms (`τ_ℛ ≅ 𝕊_ℛ[1]`, `τ_ℛ⁶ ≅ σ_ℛ[11]`, `τ_ℛ¹² ≅ [22]`, `𝕊_ℛ⁶ ≅ σ_ℛ[5]`, `𝕊_ℛ¹² ≅ [10]`), and `theorem_1_2`.

## 2. Scope and Explicit Interface Boundary (`PrintedInputsThm11` and `PrintedInputsThm12`)
This is a **partial** formalization: all cited external theorems and unformalized geometric sheaf-level steps enter as typed structure fields in `E6Adjoint/Geometry/E6AdjointPinning.lean` (`PrintedInputsThm11`) and `E6Adjoint/Geometry/Section5Pinning.lean` (`PrintedInputsThm12`), with zero custom `axiom` declarations.
- **Cited external printed theorems:** `[Bot57, Thm IV' p. 228]` / `[Wey03, Cor 4.1.9 p. 115, §5.1]` (BBW and Levi `A₅` filtrations), `[Har77, III.7]` / `[BK89]` / `[Bon89]` (Serre duality `𝕊_X = (-)(-11)[21]`, admissibility, cyclic prefix rotation, codimension-1 orthogonal complement), `[BKS21, Thm 3.1 p. 19 & App A.1 p. 32]`, `[Smi26, Thm 1.1 p. 2, Lem 3.2(4), Lem 4.8, Prop 4.11]`, `[Ver96]` (Verdier octahedral property on `D^b(X)`), `[Gab72]` / `[Bon89]` / `[KS20]` (`D^b(A₂)` classification), `[Bon89, Thm 6.2]` / `[Kel94]` (tilting equivalence), `[RZ03]` / `[Yek99]` / `[Kel94]` (two-sided tilting bimodule rigidity).
- **Paper-specific geometric steps assumed as typed interface fields:**
  1. Section 2.1 bundle and contact pinning (`cohAll`, `O_iso_S0`, `Ttilde_twist_pure`, `sigma_*`, `contact_triangles`).
  2. Propositions 2.1–2.2 monad and exterior-power Postnikov filtrations (`monad_M2_triangles`, `filt_Vn`, `monad_Mn_filt`, `monad_L2_filt`, `monad_end_filt`; exact binomial multiplicities and alternating `K₀` rank conservation `= 0` are kernel-verified in `monad_alt_rank_conservation`).
  3. Lemma 3.3 critical-twist Schur non-lifting (`schur_root_nonlifting`, gated on the kernel-verified root obstruction `lemma_3_3_root_witness`).
  4. Proposition 4.1(1)–(2) `F₄/P₁` zero-locus category, restriction triangle `T̃_Y(t) → T̃_X|_{Y_s}(t) → 𝒰_Y(t)`, and Koszul filtrations (`f4_smirnov_koszul_data`; Proposition 4.1(1) Koszul acyclicity and Proposition 4.1(3) spanning are proved).
  5. Proposition 4.2 relative-BBW Fourier–Mukai Postnikov filtrations (`cayley_bks21_fm`; all 14 `D₅ → L_{1,2}` branchings and 44 Cayley rows are kernel-verified and Proposition 4.2(1) pullback is proved).
  6. Proposition 5.4 Euler-operator surjectivity (`bbw_euler_composition_surj` in `PrintedInputsThm12`, gated on `prop_5_4_euler_sl6_check` `27 · 27 = 650 + 78 + 1`; rank-nullity `729 - 728 = 1` and the long exact sequence are proved in `prop_5_4_adjacent_ext`).

## 3. Complete 352 / 352 Kernel-Verified Appendix A DAG and Geometry Bridge
- `E6Adjoint/Combinatorics/Proofs/CayleyAndMonadEnd.lean`: all **352 / 352** Appendix A rows (`appA_all_352_verified`, `checkAll352_eq_replicate`), including all 14 `D₅ → L_{1,2}` branchings (`cayleyBranch_dim_check`), all 10 × 27 `[BKS21, Thm 3.1]` activations, all 44 Cayley rows, all 3 `MonadEnd` rows (`319, 342, 343`), and exact alternating `K₀` rank conservation (`monad_alt_rank_conservation`).
- `E6Adjoint/Combinatorics/GeometryBridge.lean`: exact equality between combinatorial `Wt/cartan/refl/sigma/dualL/LDom/r.rank` and geometric `E6Weight/e6CartanMatrix/e6SimpleRefl/sigmaWeight/lp2Dual/IsLP2Dominant/lp2Rank` across all 352 rows (`certTable_all_LDom`, `lp2Rank_certTable_eq`, `lemma_3_3_root_witness`).

## 4. Reusable Pure-Mathlib Foundations
- `E6Adjoint/Foundations/TriangulatedSOD.lean` and `TriangulatedCalculus.lean`: triangulated semiorthogonal decompositions, mutations, Karoubian retract closure, Postnikov filtration calculus, Lefschetz minimality criterion, and codimension-1 fullness transfer.
- `E6Adjoint/Foundations/GluedVectorBundle.lean` and `GroupSchemeHomogeneous.lean`: glued locally free bundles and Hopf-algebraic principal/homogeneous bundles.

## 5. Verification and Audit
- Run `bash scripts/check.sh` to verify `FROZEN_STATEMENTS_SHA256SUMS`, source hygiene (`scripts/audit.py --scan`), full compilation (`lake --no-cache build`), and kernel dependency audit of every declaration in `CLAIM_MAP.tsv`.
- Run `lake env lean PrintAxioms.lean` to inspect all 87 headline declarations directly; every declaration uses only `[propext, Classical.choice, Quot.sound]`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
