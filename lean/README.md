<!-- LIVE-LINKS-START -->
**Partial formalization checked by Lean 4 (and Comparator with nanoda) — scope notice: revision `4146c213` does NOT establish Theorems 1.1 or 1.2 on `E₆/P₂`.**

This Lean revision (`4146c213`) **does not establish either headline theorem (`E6Adjoint.Proofs.Section4.theorem_1_1` or `E6Adjoint.Proofs.Section5.theorem_1_2`) on `E₆/P₂`**. Beyond assuming steps of this paper's own proof alongside cited theorems inside `PrintedInputsThm11` and `PrintedInputsThm12` (Section 2.1 bundle and contact pinning, Propositions 2.1–2.2 monad and exterior-power Postnikov filtrations, Lemma 3.3 `schur_root_nonlifting`, Proposition 4.1(1)–(2) `f4_smirnov_koszul_data`, Proposition 4.2 `cayley_bks21_fm`, and Proposition 5.4 `bbw_euler_composition_surj`), independent audit confirmed that `PrintedInputsThm11` and `PrintedInputsThm12` contain unsatisfiable and mutually inconsistent interface fields (`schur_root_nonlifting` quantifies over all distinguished triangles including split triangles; `bbw_pair_vanish`, `bbw_single_trivial_ext`, and `bbw_single_deg_ext` omit Levi-minusculeness guards and imply `PrintedInputsThm11 → False` unconditionally; `bk89_codim1_orth_generated_by_nonzero` omits exceptionality/Karoubian closure; and `filt_Vn` reverses `HasFiniteFiltration` quotient-first order). Consequently, **14 of 26 `CLAIM_MAP.tsv` rows** (including both compared headline declarations `theorem_1_1` and `theorem_1_2`) are **vacuously proved** in this revision. The remaining **12 of 26 `CLAIM_MAP.tsv` rows** do not depend on `PrintedInputsThm11` or `PrintedInputsThm12` and remain genuinely, non-vacuously proved in Lean 4 (`v4.37.1`, standard Lean axioms only, no custom axioms). The paper's own mathematics (version 2) is unaffected; a repaired formalization is in progress.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | kernel checks every proof against the stated Lean theorems (12 of 26 mapped rows non-vacuous; 14 of 26 vacuous due to inconsistent `PrintedInputsThm11`/`PrintedInputsThm12` in `4146c213`) | passed |
| nanoda | independent proof checker, run on every compared theorem | configured |
| Comparator | compares the solution declarations against the challenge statements in `RegistryChallenge.lean` (both compared headline declarations vacuous in `4146c213`) | configured |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_exceptional-collections-e6-adjoint-grassmannian/
<!-- LIVE-LINKS-END -->

# Kuznetsov and Smirnov's (2021) Conjecture Proved for the E6 Adjoint Variety

Theorem numbers as in version 1 of the paper.

Lean 4 source: https://github.com/david44hello/paper_exceptional-collections-e6-adjoint-grassmannian/tree/main/lean

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_exceptional-collections-e6-adjoint-grassmannian).

## What is proved (and what is vacuous in revision `4146c213`)

**This Lean revision (`4146c213`) does not establish Theorem 1.1 or Theorem 1.2 on `E₆/P₂`.**

Across the 26 mapped entries in [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) (all compiled in Lean 4 `v4.37.1`, pure Mathlib `v4.37.1`, using only Lean's standard axioms and no custom axioms):

- **12 unaffected rows (genuinely proved, completely independent of `PrintedInputsThm11` and `PrintedInputsThm12`):** `highestRoot_eq_omega2`, `lp2Rank_certTable_eq`, `f4Sample_preserves_cartanCubic`, `homogeneousVectorBundle_locallyFree`, `monad_alt_rank_conservation`, `rightMutation_leftMutation_iso`, `mem_of_single_missing_piece`, `prop_3_4_irreducible_pairs_proof`, `appA_all_352_verified`, `prop_4_1_koszul_acyclic_proof`, `lemma_5_2_tauR_powers`, and `end_biproduct_iso_pathAlgebra_E6` (with `e6PathAlgebra_aut_inner`). These certify the `E₆` Cartan/root/`F₄`-orbit calculations, glued homogeneous-bundle local freeness, exact binomial `K₀` monad rank conservation, abstract triangulated-category mutation and filtration calculus, backward-pair and Koszul-acyclicity checks, the full 352-node Appendix A DAG verification, `τ_ℛ` power formulas, and the `End(⨁ T_col) ≃ₐ[k] k Q_{E₆}` / inner-automorphism algebra proofs.
- **14 affected rows (vacuously proved in revision `4146c213` because `PrintedInputsThm11` and `PrintedInputsThm12` are unsatisfiable on `E₆/P₂` and unconditionally inconsistent, `PrintedInputsThm11 → False`):** `lemma_3_1_vanish`, `lemma_3_2_Ttilde_exceptional`, `lemma_3_3_S1_Ttilde`, `dag_352_all_in_T`, `theorem_1_1_part1`, `theorem_1_1_part2`, `theorem_1_1_part3`, `theorem_1_1`, `lemma_5_1_direct_residual`, `eq_5_4_C6_full_exceptional`, `prop_5_3_ext_table`, `prop_5_4_adjacent_ext`, `theorem_5_5_periodicity`, and `theorem_1_2`.

[`RegistryChallenge.lean`](RegistryChallenge.lean) states the two compared headline declarations (`E6Adjoint.Proofs.Section4.theorem_1_1` and `E6Adjoint.Proofs.Section5.theorem_1_2`), and [`RegistrySolution.lean`](RegistrySolution.lean) re-exports `E6Adjoint` under the same names. Because both declarations take `PrintedInputsThm11` (directly or via `PrintedInputsThm12`), **both compared headline declarations are vacuous in revision `4146c213` and do not establish Theorems 1.1 or 1.2 on `E₆/P₂`**.

| Paper | Lean | Status in `4146c213` | Scope & Hypotheses |
| --- | --- | --- | --- |
| Theorem 1.1(1)–(3) | `E6Adjoint.Proofs.Section4.theorem_1_1` | **Vacuous in `4146c213` (does NOT establish Theorem 1.1 on `E₆/P₂`)** | Intended target: `σ*`-invariant length-66 rectangular Lefschetz collection `𝒩`, fullness of the 72-object pure-bundle collection `𝒞₁` (ranks `≤ 56`), minimal full Lefschetz decomposition `ℒ_min`, `M₇ ≅ 𝒮^{3ω₆}`, and mutated prefix-truncated collection `A_mut` `(8, 8, 8, 6^8)`. Takes `D : E6AdjointObjects k`, `hCore`, `T`, `sigmaStar`, `hH`, and `PrintedInputsThm11`, which is unsatisfiable on `E₆/P₂` and implies `False` in `4146c213`. |
| Theorem 1.2(1)–(3) | `E6Adjoint.Proofs.Section5.theorem_1_2` | **Vacuous in `4146c213` (does NOT establish Theorem 1.2 on `E₆/P₂`)** | Intended target: direct residual objects `E, F ∈ ℛ = 𝒩^⊥`, `τ_ℛ^m(E), τ_ℛ^m(F)` (`0 ≤ m ≤ 11`), functor isomorphisms `τ_ℛ ≅ 𝕊_ℛ[1]`, `τ_ℛ⁶ ≅ σ_ℛ[11]`, `τ_ℛ¹² ≅ [22]`, `𝕊_ℛ⁶ ≅ σ_ℛ[5]`, `𝕊_ℛ¹² ≅ [10]`, full 6-object collection `𝒞₆`, strong bipartite tilting collection `T_col`, and `ℛ ≃ D^b(E₆)`. Takes `D`, `hCore`, `T`, `sigmaStar`, `hN`, `tauR`, `sigmaR`, `serreR`, `hB0`, and `PrintedInputsThm12` (which contains `PrintedInputsThm11`, hence is unsatisfiable and inconsistent in `4146c213`). |

## Assumptions, scope, and verified interface defects in `4146c213`

This is a **partial** formalization: external results and unformalized sheaf-level steps enter as explicit typed Lean parameters (`PrintedInputsThm11`, `PrintedInputsThm12`) rather than custom `axiom` declarations, and several substantial geometric steps proved in the paper remain assumed as interface fields rather than proved here from scheme-level cohomology.

In revision `4146c213`, independent audit verified **four classes of interface defects** making `PrintedInputsThm11` (and hence `PrintedInputsThm12`) unsatisfiable on `D^b(E₆/P₂)` and unconditionally inconsistent (`PrintedInputsThm11 → False`):

- **Intended external theorem interfaces (with verified defects in `4146c213`):**
  - **Borel–Bott–Weil and Levi `A₅` (`GL₆`) tensor/plethysm filtrations** (intended to encode `[Bot57, Thm IV']`, `[Wey03, Cor 4.1.9, §5.1]`): **DEFECTIVE / INCONSISTENT IN `4146c213`.** The typed Lean fields `bbw_pair_vanish` (`E6AdjointPinning.lean:410–414`), `bbw_single_trivial_ext` (`418–423`), and `bbw_single_deg_ext` (`424–430`) omit the Levi-minusculeness guard on the second argument of `tensorMinuscule`. Consequently, they do **not** accurately encode `[Bot57]`/`[Wey03]`, fail on `D^b(E₆/P₂)` (for example at `(ω₁, ω₁+ω₆)` where `dim Hom = 27`), make `PrintedInputsThm11 → False` unconditionally (at `lam = (1,0,0,0,0,1)`, `mu = (0,-1,0,1,0,0)` where `bbw_single_trivial_ext` and `bbw_pair_vanish` directly contradict each other), and contradict `P12.bbw_euler_composition_surj` at `(2ω₁, 3ω₁)`.
  - **Serre duality `𝕊_X = (-)(-11)[21]`, admissibility, cyclic Serre prefix rotation, and codimension-1 orthogonal complement** (intended to encode `[Har77, III.7]`, `[BK89]`, `[Bon89]`): **DEFECTIVE IN `4146c213`.** The typed Lean field `bk89_codim1_orth_generated_by_nonzero` (`E6AdjointPinning.lean:584–592`) universally quantifies over every nonzero `R ∈ U.rightOrthogonal` without requiring exceptionality (`IsExceptional k R`) or Karoubian closure, so it does **not** accurately encode `[BK89]`/`[Bon89]` and fails on `D^b(E₆/P₂)` (counterexample `R = E₀' ⊕ E₀'[1]`).
  - **Remaining cited external printed theorems** (not proved here; entered as fields of `PrintedInputsThm11` and `PrintedInputsThm12`): full 27-object Lefschetz collection on `E₆/P₁` (`[BKS21, Thm 3.1, App A.1]`), self-duality / 24-object collection / Nakayama spanning on `F₄/P₁` (`[Smi26, Thm 1.1, Lem 3.2(4), Lem 4.8, Prop 4.11]`), Verdier's octahedral property on `D^b(X)` (`[Ver96]`), Gabriel's classification for `D^b(A₂)` (`[Gab72]`, `[Bon89]`), Bondal–Keller tilting equivalence `ℛ ≃ D^b(k Q_{E₆})` (`[Bon89, Thm 6.2]`, `[Kel94]`), and two-sided tilting bimodule rigidity for dg-enhanced autoequivalences (`[RZ03]`, `[Yek99]`, `[Kel94]`).
- **Paper-specific steps assumed as typed interface fields** (rather than proved here from scheme-level cohomology, with verified defects in `4146c213` noted):
  1. **Section 2.1 geometric pinning (`PrintedInputsThm11`):** `cohAll`, `O_iso_S0`, `Ttilde_twist_pure`, `sigma_O_iso`, `sigma_Ttilde_iso`, `sigma_comm_T`, `sigma_inv_iso`, and the contact triangles `contact_triangles`.
  2. **Propositions 2.1 and 2.2 (`monad_M2_triangles`, `filt_Vn`, `monad_Mn_filt`, `monad_L2_filt`, `monad_end_filt` in `PrintedInputsThm11`):** the monad and Koszul exterior-power Postnikov filtrations in `D^b(X)` (Lean non-vacuously kernel-verifies exact binomial multiplicities and alternating `K₀` rank conservation `= 0` in `monad_alt_rank_conservation`, but does not construct the sheaf-level monads). **DEFECT IN `4146c213`:** `filt_Vn` (`E6AdjointPinning.lean:445–454`) reverses the quotient-first order of `HasFiniteFiltration.cons` (`TriangulatedCalculus.lean:321`), listing the subbundle `𝒮^{ω₁}(-1)` first despite `Hom(𝒪_X, 𝒮^{ω₁}(-1)) = 0`.
  3. **Lemma 3.3 critical-twist Schur non-lifting (`schur_root_nonlifting` in `PrintedInputsThm11`, `E6AdjointPinning.lean:367–382`):** **DEFECTIVE / UNSATISFIABLE IN `4146c213`.** Rather than binding `triTan` to the non-split contact triangle from `contact_triangles 0`, `schur_root_nonlifting` universally quantifies over **every** distinguished triangle `triTan` with `obj₁ = 𝒮^{ω₄}(-1)` and `obj₃ = 𝒪_X(1)`. Instantiating at the split triangle (`mor₃ = 0`) forces the zero map on `Hom(𝒮^{aω₁}(1-a), 𝒪_X(1)) ≅ V(aω₆)` (dimensions `27, 351, 3003` for `a = 1, 2, 3`) to be bijective, making `PrintedInputsThm11` unsatisfiable on `E₆/P₂` (alongside the unguarded `bbw_*` fields, `bk89_codim1_orth_generated_by_nonzero`, and `filt_Vn` above).
  4. **Proposition 4.1(1)–(2) (`f4_smirnov_koszul_data` in `PrintedInputsThm11`):** assumes the smooth zero-locus `F₄/P₁` category `𝒞s s`, the restriction triangle `T̃_Y(t) → T̃_X|_{Y_s}(t) → 𝒰_Y(t)`, and the three Koszul filtrations (Lean non-vacuously proves Koszul acyclicity `prop_4_1_koszul_acyclic_proof`, unaffected by `PrintedInputsThm11`).
  5. **Proposition 4.2 relative-BBW Fourier–Mukai filtrations (`cayley_bks21_fm` in `PrintedInputsThm11`):** existentially packages the `D^b(E₆/P_p)` category, functor `Φ`, and relative-BBW Postnikov filtration on `cayleyPushforward` (Lean non-vacuously kernel-verifies all 14 `D₅ → L_{1,2}` branchings and 44 Cayley rows in `appA_all_352_verified`).
  6. **Proposition 5.4 Euler-operator surjectivity (`bbw_euler_composition_surj` in `PrintedInputsThm12`):** assumes the single-object left mutation `W → 𝒮^{3ω₁} → K₁` with `dim Hom(E, W) = 729`, `dim Hom(E, 𝒮^{3ω₁}) = 728`, higher Ext vanishing, and surjectivity of `(E ⟶ W) → (E ⟶ 𝒮^{3ω₁})`. In `4146c213`, this also conflicts with the unguarded `bbw_pair_vanish` field at `(2ω₁, 3ω₁)`.

## Conflicting comments inside preserved `.lean` files

To keep the archived Lean source files of revision `4146c213` and `FROZEN_STATEMENTS_SHA256SUMS` byte-identical in this documentation-only correction, the following embedded `.lean` docstrings and headers are preserved verbatim and are **superseded by this `README.md`**:

- `RegistryChallenge.lean` (lines 12–18, 50–52, 82–84): docstrings describe `PrintedInputsThm11`/`PrintedInputsThm12` as valid encodings of cited external theorems and paper steps.
- `E6Adjoint/Geometry/E6AdjointPinning.lean` (lines 17–39, 300–314, 361–366, 401–402, 560–562): docstrings describe `schur_root_nonlifting` as restricted to the contact triangle and attribute the unguarded `bbw_*` and `bk89_codim1_orth_generated_by_nonzero` fields to `[Bot57]`/`[Wey03]`/`[BK89]`/`[Bon89]`.
- `E6Adjoint/Geometry/Section5Pinning.lean` (lines 14–28, 523–536): docstrings describe `PrintedInputsThm12` as extending `PrintedInputsThm11` with external printed theorems only and do not mention the `PrintedInputsThm11 → False` / `(2ω₁, 3ω₁)` inconsistency.
- `E6Adjoint/Proofs/Section3_Exceptionality.lean`, `E6Adjoint/Proofs/Section4_Fullness.lean`, `E6Adjoint/Proofs/Section5_Periodicity.lean`, and `E6Adjoint/Proofs/Section5_ResidualE6.lean`: module headers summarize Theorems 1.1–1.2 as proved from `PrintedInputsThm11`/`PrintedInputsThm12`.

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for the proof guide and [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the full claim-by-claim map (14 affected rows vs 12 unaffected rows).

## How to verify

Install Lean `v4.37.1` via `elan` (<https://lean-lang.org/install/>), then from this folder run:

```bash
bash scripts/check.sh
```

Expected final output:

```text
PASS Build, source scan and mapped declaration audit.
```

To compare the solution declarations against the challenge statements in `RegistryChallenge.lean`:

```bash
lake comparator --config comparator.json
lake comparator --paranoid --config comparator.json
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
