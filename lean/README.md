<!-- LIVE-LINKS-START -->
**Partial formalization checked by Lean 4 (and Comparator with nanoda).**

Theorems 1.1 and 1.2 are proved from explicit hypothesis structures (`PrintedInputsThm11`, `PrintedInputsThm12`; no custom axioms) encoding cited theorems together with steps of this paper's own proof assumed as typed interface fields (in both theorems: Section 2.1 bundle and contact pinning, Propositions 2.1–2.2 monad and exterior-power Postnikov filtrations, Lemma 3.3 critical-twist Schur non-lifting `schur_root_nonlifting`, Proposition 4.1(1)–(2) `F₄/P₁` restriction triangle and Koszul filtrations `f4_smirnov_koszul_data`, and Proposition 4.2 relative-BBW Fourier–Mukai filtrations `cayley_bks21_fm`; additionally in Theorem 1.2: Proposition 5.4 Euler-operator surjectivity `bbw_euler_composition_surj`).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | kernel checks every proof against the stated Lean theorems | passed |
| nanoda | independent proof checker, run on every compared theorem | configured |
| Comparator | the theorems that are proved match the challenge statements in `RegistryChallenge.lean` | configured |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_exceptional-collections-e6-adjoint-grassmannian/
<!-- LIVE-LINKS-END -->

# Kuznetsov and Smirnov's (2021) Conjecture Proved for the E6 Adjoint Variety

Theorem numbers as in version 1 of the paper.

Lean 4 source: https://github.com/david44hello/paper_exceptional-collections-e6-adjoint-grassmannian/tree/main/lean

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_exceptional-collections-e6-adjoint-grassmannian).

## What is proved

This partial formalization proves in Lean 4 (`v4.37.1`, pure Mathlib `v4.37.1`) the combinatorial, representation-theoretic weight, triangulated-category, 352-node Appendix A DAG, derived-mutation, and quiver-equivalence arguments for **Theorems 1.1 and 1.2** from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and no custom axioms, conditional on cited external theorems and the explicitly listed geometric-pinning steps of the paper packaged in `PrintedInputsThm11` and `PrintedInputsThm12`.

[`RegistryChallenge.lean`](RegistryChallenge.lean) states the two compared headline theorems (`E6Adjoint.Proofs.Section4.theorem_1_1` and `E6Adjoint.Proofs.Section5.theorem_1_2`), and [`RegistrySolution.lean`](RegistrySolution.lean) re-exports the library `E6Adjoint` proving both under the same names.

| Paper | Lean | Result | Hypotheses |
| --- | --- | --- | --- |
| Theorem 1.1(1)–(3) | `E6Adjoint.Proofs.Section4.theorem_1_1` | `σ*`-invariant rectangular Lefschetz collection `𝒩` of length 66; fullness of the 72-object pure-bundle collection `𝒞₁` (ranks `≤ 56`) via all 352/352 Appendix A rows; minimal full Lefschetz decomposition `ℒ_min`, `M₇ ≅ 𝒮^{3ω₆}`, and mutated prefix-truncated collection `A_mut` with support `(8, 8, 8, 6^8)` | `D : E6AdjointObjects k`, `hCore`, `T`, `sigmaStar`, `hH`, and `PrintedInputsThm11` (cited external theorems plus the paper-specific geometric interface fields listed under Assumptions and scope below) |
| Theorem 1.2(1)–(3) | `E6Adjoint.Proofs.Section5.theorem_1_2` | Direct residual membership & orthogonality of `E, F ∈ ℛ = 𝒩^⊥` and `τ_ℛ^m(E), τ_ℛ^m(F) ≅ L_𝒩(𝒮(m-1))` (`0 ≤ m ≤ 11`); exact functor isomorphisms `τ_ℛ ≅ 𝕊_ℛ[1]`, `τ_ℛ⁶ ≅ σ_ℛ[11]`, `τ_ℛ¹² ≅ [22]`, `𝕊_ℛ⁶ ≅ σ_ℛ[5]`, `𝕊_ℛ¹² ≅ [10]`; full 6-object collection `𝒞₆`, strong bipartite tilting collection `T_col` with `End_ℛ(⨁ T_col) ≃ₐ[k] k Q_{E₆}`, and exact equivalence `ℛ ≃ D^b(E₆)` | `D`, `hCore`, `T`, `sigmaStar`, `hN`, `tauR`, `sigmaR`, `serreR`, `hB0`, and `PrintedInputsThm12` (including `PrintedInputsThm11`, cited external theorems, and Proposition 5.4 geometric interface `bbw_euler_composition_surj` listed below) |

## Assumptions and scope

This is a **partial** formalization: all external results and unformalized sheaf-level steps enter as explicit typed Lean parameters (`PrintedInputsThm11`, `PrintedInputsThm12`) rather than custom `axiom` declarations, and several substantial geometric steps proved in the paper remain assumed as interface fields rather than proved here from scheme-level cohomology:

- **Cited external printed theorems** (not proved here; entered as fields of `PrintedInputsThm11` and `PrintedInputsThm12`):
  - Borel–Bott–Weil and Levi `A₅` (`GL₆`) tensor/plethysm filtrations (`[Bot57, Thm IV']`, `[Wey03, Cor 4.1.9, §5.1]`).
  - Serre duality `𝕊_X = (-)(-11)[21]`, admissibility of finite exceptional collections and SOD components, cyclic Serre prefix rotation, and codimension-1 orthogonal complement (`[Har77, III.7]`, `[BK89]`, `[Bon89]`).
  - Full 27-object Lefschetz collection on `E₆/P₁` (`[BKS21, Thm 3.1, App A.1]`) and self-duality / 24-object collection / Nakayama spanning on `F₄/P₁` (`[Smi26, Thm 1.1, Lem 3.2(4), Lem 4.8, Prop 4.11]`).
  - Verdier's octahedral property on `D^b(X)` (`[Ver96]`), Gabriel's classification for `D^b(A₂)` (`[Gab72]`, `[Bon89]`), Bondal–Keller tilting equivalence `ℛ ≃ D^b(k Q_{E₆})` (`[Bon89, Thm 6.2]`, `[Kel94]`), and two-sided tilting bimodule rigidity for dg-enhanced autoequivalences (`[RZ03]`, `[Yek99]`, `[Kel94]`).
- **Paper-specific steps assumed as typed interface fields** (rather than proved here from scheme-level cohomology):
  1. **Section 2.1 geometric pinning (`PrintedInputsThm11`):** `cohAll`, `O_iso_S0`, `Ttilde_twist_pure`, `sigma_O_iso`, `sigma_Ttilde_iso`, `sigma_comm_T`, `sigma_inv_iso`, and the contact triangles `contact_triangles`.
  2. **Propositions 2.1 and 2.2 (`monad_M2_triangles`, `filt_Vn`, `monad_Mn_filt`, `monad_L2_filt`, `monad_end_filt` in `PrintedInputsThm11`):** the monad and Koszul exterior-power Postnikov filtrations in `D^b(X)` (Lean kernel-verifies the exact binomial multiplicities and alternating `K₀` rank conservation `= 0` in `monad_alt_rank_conservation`, but does not construct the sheaf-level monads).
  3. **Lemma 3.3 critical-twist Schur non-lifting (`schur_root_nonlifting` in `PrintedInputsThm11`):** assumes bijectivity of the contact connecting map `f ↦ f ≫ triTan.mor₃` at `t = 1 - a` (`a = 1, 2, 3`), gated on the kernel-verified root obstruction `lemma_3_3_root_witness`.
  4. **Proposition 4.1(1)–(2) (`f4_smirnov_koszul_data` in `PrintedInputsThm11`):** assumes the smooth zero-locus `F₄/P₁` category `𝒞s s`, the restriction triangle `T̃_Y(t) → T̃_X|_{Y_s}(t) → 𝒰_Y(t)`, and the three Koszul filtrations (Lean proves Koszul acyclicity `prop_4_1_koszul_acyclic_proof` and Proposition 4.1(3) spanning).
  5. **Proposition 4.2 relative-BBW Fourier–Mukai filtrations (`cayley_bks21_fm` in `PrintedInputsThm11`):** existentially packages the `D^b(E₆/P_p)` category, functor `Φ`, and relative-BBW Postnikov filtration on `cayleyPushforward` (Lean kernel-verifies all 14 `D₅ → L_{1,2}` branchings and 44 Cayley rows and proves Proposition 4.2(1) pullback).
  6. **Proposition 5.4 Euler-operator surjectivity (`bbw_euler_composition_surj` in `PrintedInputsThm12`):** assumes the single-object left mutation `W → 𝒮^{3ω₁} → K₁` with `dim Hom(E, W) = 729`, `dim Hom(E, 𝒮^{3ω₁}) = 728`, higher Ext vanishing, and surjectivity of `(E ⟶ W) → (E ⟶ 𝒮^{3ω₁})` (Lean kernel-verifies `27 · 27 = 650 + 78 + 1` in `prop_5_4_euler_sl6_check` and proves `Ext^•_ℛ(E, τ_ℛ E) = k[+1]` by rank-nullity `729 - 728 = 1` and the long exact sequence in `prop_5_4_adjacent_ext`).

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for the proof guide and [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the full claim-by-claim map.

## How to verify

Install Lean `v4.37.1` via `elan` (<https://lean-lang.org/install/>), then from this folder run:

```bash
bash scripts/check.sh
```

Expected final output:

```text
PASS Build, source scan and mapped declaration audit.
```

To compare the proved declarations against the challenge statements in `RegistryChallenge.lean`:

```bash
lake comparator --config comparator.json
lake comparator --paranoid --config comparator.json
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
