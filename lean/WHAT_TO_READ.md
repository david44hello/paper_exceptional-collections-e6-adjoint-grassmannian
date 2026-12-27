# Proof Guide — Kuznetsov and Smirnov's (2021) Conjecture Proved for the E6 Adjoint Variety

**Scope Notice (revision `4146c213`):** **This Lean revision does NOT establish Theorem 1.1 or Theorem 1.2 on `E₆/P₂`.** Independent audit confirmed four interface-defect classes in `PrintedInputsThm11` (and hence `PrintedInputsThm12`) that make those structures unsatisfiable on `D^b(E₆/P₂)` and unconditionally inconsistent (`PrintedInputsThm11 → False`). Accordingly, **14 of 26 `CLAIM_MAP.tsv` rows** (including `theorem_1_1` and `theorem_1_2`) are **vacuously proved** in this revision, while **12 of 26 `CLAIM_MAP.tsv` rows** do not depend on `PrintedInputsThm11` or `PrintedInputsThm12` and remain genuinely proved. The paper's own mathematics (version 2) is unaffected; a repaired formalization is in progress.

Theorem numbers match version 1 of *Kuznetsov and Smirnov's (2021) Conjecture Proved for the E6 Adjoint Variety*.

## 1. Headline Statements and Proofs (Vacuous in Revision `4146c213`)
- **Statements:** `E6Adjoint/MainStatements.lean` defines `Theorem_1_1_Statement` and `Theorem_1_2_Statement` on the homogeneous bundles `D.S_bundle`, contact extension `D.tildeTangent`, twist `T`, involution `sigmaStar`, admissibility data `hH, hN, hB0`, and residual functors `tauR, sigmaR, serreR`.
- **Compared challenge/solution pair (vacuous in `4146c213`):** `RegistryChallenge.lean`, `RegistrySolution.lean`, and `comparator.json` expose `E6Adjoint.Proofs.Section4.theorem_1_1` and `E6Adjoint.Proofs.Section5.theorem_1_2` for `lake comparator` (`nanoda`). Both take `PrintedInputsThm11` (directly or via `PrintedInputsThm12`) and therefore **do not establish Theorems 1.1 or 1.2 on `E₆/P₂`** in this revision.
- **14 affected `CLAIM_MAP.tsv` rows (vacuous in `4146c213`):**
  - `E6Adjoint/Proofs/Section3_Exceptionality.lean`: `lemma_3_1_vanish`, `lemma_3_2_Ttilde_exceptional`, `lemma_3_3_S1_Ttilde` (direct call to defective `schur_root_nonlifting`, alongside `lemma_3_3_S6_Ttilde`), `theorem_1_1_part1`.
  - `E6Adjoint/Proofs/Section4_Fullness.lean`: `dag_352_all_in_T`, `theorem_1_1_part2`, `theorem_1_1_part3`, `theorem_1_1`.
  - `E6Adjoint/Proofs/Section5_Periodicity.lean` & `Section5_ResidualE6.lean`: `lemma_5_1_direct_residual`, `eq_5_4_C6_full_exceptional`, `prop_5_3_ext_table`, `prop_5_4_adjacent_ext`, `theorem_5_5_periodicity`, `theorem_1_2`.
- **12 unaffected `CLAIM_MAP.tsv` rows (genuinely proved, independent of `PrintedInputsThm11`/`PrintedInputsThm12`):**
  - Geometry, combinatorics, and foundations: `highestRoot_eq_omega2`, `lp2Rank_certTable_eq`, `f4Sample_preserves_cartanCubic`, `homogeneousVectorBundle_locallyFree`, `monad_alt_rank_conservation`, `rightMutation_leftMutation_iso`, `mem_of_single_missing_piece`, `prop_3_4_irreducible_pairs_proof`, `appA_all_352_verified`, `prop_4_1_koszul_acyclic_proof`.
  - Section 5 pure-algebra / categorical results: `lemma_5_2_tauR_powers` (`E6Adjoint/Proofs/Section5_Periodicity.lean`), `end_biproduct_iso_pathAlgebra_E6` (`E6Adjoint/Geometry/Section5Pinning.lean`), and `e6PathAlgebra_aut_inner` (`E6Adjoint/Combinatorics/Proofs/Section5Helpers.lean`).

## 2. Scope, Interface Boundary, and Verified Defects (`PrintedInputsThm11` and `PrintedInputsThm12`)
This is a **partial** formalization: external theorems and unformalized geometric sheaf-level steps enter as typed structure fields in `E6Adjoint/Geometry/E6AdjointPinning.lean` (`PrintedInputsThm11`) and `E6Adjoint/Geometry/Section5Pinning.lean` (`PrintedInputsThm12`), with zero custom `axiom` declarations.

**Four verified interface-defect classes in revision `4146c213`:**
1. **`schur_root_nonlifting` (`E6AdjointPinning.lean:367–382`):** quantifies over every distinguished triangle `triTan` with `obj₁ = 𝒮^{ω₄}(-1)` and `obj₃ = 𝒪_X(1)` rather than the non-split contact triangle from `contact_triangles 0`; the split triangle (`mor₃ = 0`) makes the required map zero on nonzero `Hom` spaces (`dim = 27, 351, 3003`), falsifying `PrintedInputsThm11` on `D^b(E₆/P₂)`.
2. **`bbw_pair_vanish` (`410–414`), `bbw_single_trivial_ext` (`418–423`), `bbw_single_deg_ext` (`424–430`):** omit the Levi-minusculeness guard on the second argument of `tensorMinuscule`. They fail on `D^b(E₆/P₂)` (e.g., at `(ω₁, ω₁+ω₆)` where `dim Hom = 27`), make **`PrintedInputsThm11 → False` unconditionally** (contradiction at `lam = (1,0,0,0,0,1)`, `mu = (0,-1,0,1,0,0)`), and contradict `P12.bbw_euler_composition_surj` at `(2ω₁, 3ω₁)`. Consequently, these fields do not faithfully encode `[Bot57]`/`[Wey03]`.
3. **`bk89_codim1_orth_generated_by_nonzero` (`584–592`):** omits `IsExceptional k R` / Karoubian closure (counterexample `R = E₀' ⊕ E₀'[1]`), so it does not faithfully encode `[BK89]`/`[Bon89]` and fails on `D^b(E₆/P₂)`.
4. **`filt_Vn` (`445–454`) vs `HasFiniteFiltration.cons` (`TriangulatedCalculus.lean:321`):** reverses quotient-first filtration order (`𝒮^{ω₁}(-1)` listed first despite `Hom(𝒪_X, 𝒮^{ω₁}(-1)) = 0`).

**Remaining assumed interface fields (preserved for reference):**
- Cited external printed theorems intended in `PrintedInputsThm11`/`PrintedInputsThm12`: Serre duality `𝕊_X = (-)(-11)[21]`, admissibility and cyclic rotation (`[Har77, III.7]`, `[BK89]`, `[Bon89]`), `[BKS21, Thm 3.1 & App A.1]`, `[Smi26, Thm 1.1, Lem 3.2(4), Lem 4.8, Prop 4.11]`, `[Ver96]`, `[Gab72]`/`[Bon89]`/`[KS20]`, `[Bon89, Thm 6.2]`/`[Kel94]`, and `[RZ03]`/`[Yek99]`/`[Kel94]`.
- Paper-specific geometric steps assumed as typed interface fields: Section 2.1 bundle and contact pinning (`cohAll`, `O_iso_S0`, `Ttilde_twist_pure`, `sigma_*`, `contact_triangles`), Propositions 2.1–2.2 monad/exterior-power filtrations (`monad_M2_triangles`, `filt_Vn`, `monad_Mn_filt`, `monad_L2_filt`, `monad_end_filt`), Lemma 3.3 `schur_root_nonlifting`, Proposition 4.1(1)–(2) `f4_smirnov_koszul_data`, Proposition 4.2 `cayley_bks21_fm`, and Proposition 5.4 `bbw_euler_composition_surj`.

**Conflicting comments in preserved `.lean` files:** All `.lean` files and `FROZEN_STATEMENTS_SHA256SUMS` are kept byte-identical in this docs-only correction. Readers should treat the superseded descriptions in `RegistryChallenge.lean` (lines 12–18, 50–52, 82–84), `E6Adjoint/Geometry/E6AdjointPinning.lean` (lines 17–39, 300–314, 361–366, 401–402, 560–562), `E6Adjoint/Geometry/Section5Pinning.lean` (lines 14–28, 523–536), and the module headers of `Section3_Exceptionality.lean`, `Section4_Fullness.lean`, `Section5_Periodicity.lean`, and `Section5_ResidualE6.lean` as overridden by `README.md` and this guide.

## 3. Complete 352 / 352 Kernel-Verified Appendix A DAG and Geometry Bridge (Unaffected)
- `E6Adjoint/Combinatorics/Proofs/CayleyAndMonadEnd.lean`: all **352 / 352** Appendix A rows (`appA_all_352_verified`, `checkAll352_eq_replicate`), including all 14 `D₅ → L_{1,2}` branchings (`cayleyBranch_dim_check`), all 10 × 27 `[BKS21, Thm 3.1]` activations, all 44 Cayley rows, all 3 `MonadEnd` rows (`319, 342, 343`), and exact alternating `K₀` rank conservation (`monad_alt_rank_conservation`).
- `E6Adjoint/Combinatorics/GeometryBridge.lean`: exact equality between combinatorial `Wt/cartan/refl/sigma/dualL/LDom/r.rank` and geometric `E6Weight/e6CartanMatrix/e6SimpleRefl/sigmaWeight/lp2Dual/IsLP2Dominant/lp2Rank` across all 352 rows (`certTable_all_LDom`, `lp2Rank_certTable_eq`, `lemma_3_3_root_witness`).

## 4. Reusable Pure-Mathlib Foundations (Unaffected)
- `E6Adjoint/Foundations/TriangulatedSOD.lean` and `TriangulatedCalculus.lean`: triangulated semiorthogonal decompositions, mutations, Karoubian retract closure, Postnikov filtration calculus, Lefschetz minimality criterion, and codimension-1 fullness transfer.
- `E6Adjoint/Foundations/GluedVectorBundle.lean` and `GroupSchemeHomogeneous.lean`: glued locally free bundles and Hopf-algebraic principal/homogeneous bundles.

## 5. Verification and Audit
- Run `bash scripts/check.sh` to verify `FROZEN_STATEMENTS_SHA256SUMS`, source hygiene (`scripts/audit.py --scan`), full compilation (`lake --no-cache build`), and kernel dependency audit of every declaration in `CLAIM_MAP.tsv`.
- Run `lake env lean PrintAxioms.lean` to inspect all 87 headline declarations directly; every declaration uses only `[propext, Classical.choice, Quot.sound]`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
