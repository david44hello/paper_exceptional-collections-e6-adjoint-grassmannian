-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import E6P2.Defs.Roots
public import E6P2.Defs.BBW
public import E6P2.Defs.Collection
public import E6P2.Defs.Koszul
public import E6P2.Defs.Certificate
public import E6P2.Defs.Tables
public import E6P2.Defs.Checks
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Commute.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic.Ring
public import E6P2.Proofs.Backward
public import E6P2.Proofs.Blocks
public import E6P2.Proofs.Graded
public import E6P2.Proofs.Irreducibles
public import E6P2.Proofs.Profiles
public import E6P2.Proofs.RootData
public import E6P2.Proofs.Identities
public import E6P2.Proofs.Koszul
public import E6P2.Proofs.Rows
public import E6P2.Proofs.RuleChecks

/-!
# The paper's claims

One theorem per formalized claim of the paper, named by the paper's numbering.

The paper works in bounded derived categories of coherent sheaves on `X = E₆/P₂` and related
homogeneous varieties, with `E₆`-equivariant vector bundles, and uses the Borel–Weil–Bott theorem,
mutations, Serre functors and Fourier–Mukai transforms; these are not formalized here. The rows
below are the root-system data, the Borel–Weil–Bott weight computations, the rank and dimension
counts, the combinatorics of the collections and of the verification table of Appendix A, and the
algebraic deduction of the functor identities of Theorem 1.2(2):

* Borel–Weil–Bott rows state the outcome of `bbw` (Bott's algorithm) on the weights to which the
  paper applies the Borel–Weil–Bott theorem, with the tensor decompositions printed in the paper;
* `σ`-images are stated separately (the weights `σ(ν)`), never assumed.
-/

@[expose] public section

namespace E6P2

/-! ## Section 1 and Section 2.1: the root system and the variety -/

/-- Section 2.1: `E₆` has `36` positive roots, the Levi factor `A₅` of `P₂` has `15`, so
`dim X = 36 - 15 = 21`; the highest root is `θ = α₁ + 2α₂ + 2α₃ + 3α₄ + 2α₅ + α₆ = ω₂`. -/
theorem sec_2_1_root_data :
    posRoots.length = 36 ∧ leviRoots.length = 15 ∧ posRoots.length - leviRoots.length = 21 ∧
    mk 1 2 2 3 2 1 ∈ posRoots ∧ ofRootCoords (mk 1 2 2 3 2 1) = omega 1 :=
  sec_2_1_root_data_proof

/-- Section 1 (Fano index `11`, `ω_X ≅ 𝒪_X(-11)`): the sum of the `21` positive roots with nonzero
`α₂`-coefficient (the weights of the tangent space `𝔤/𝔭₂` at the base point) is `11 ω₂`. -/
theorem sec_1_fano_index :
    ((posRoots.filter fun c => c 1 ≠ 0).map ofRootCoords).sum = mk 0 11 0 0 0 0 :=
  sec_1_fano_index_proof

/-- Section 1 (`rk K₀(X) = 72 = |W(E₆)|/|W(A₅)|`): the roots of `E₆` (in fundamental-weight
coordinates) are `72` distinct weights, they contain `θ = ω₂`, and the simple reflections permute
them. -/
theorem sec_1_K0_rank :
    let roots := (posRoots ++ posRoots.map (fun c => -c)).map ofRootCoords
    roots.length = 72 ∧ roots.Nodup ∧ omega 1 ∈ roots ∧
      ∀ μ ∈ roots, ∀ i : Fin 6, refl i μ ∈ roots :=
  sec_1_K0_rank_proof

/-- Section 2.1 and Section 1.1: ranks of the bundles used (`𝒪_X(t)`, `𝒮^{kω₁}`, `𝒮^{kω₆}` of ranks
`1, 6, 21, 56`; `𝒮^{ω₅}`, `𝒮^{ω₃}` of rank `15`; `𝒮^{ω₄}` of rank `20`; `𝒮^{ω₁+ω₆}` of rank `35`), and
twisting by `𝒪_X(t)` does not change the rank. -/
theorem sec_2_1_ranks :
    rankL (mk 0 0 0 0 0 0) = 1 ∧
    rankL (mk 1 0 0 0 0 0) = 6 ∧ rankL (mk 2 0 0 0 0 0) = 21 ∧ rankL (mk 3 0 0 0 0 0) = 56 ∧
    rankL (mk 0 0 0 0 0 1) = 6 ∧ rankL (mk 0 0 0 0 0 2) = 21 ∧ rankL (mk 0 0 0 0 0 3) = 56 ∧
    rankL (mk 0 0 0 0 1 0) = 15 ∧ rankL (mk 0 0 1 0 0 0) = 15 ∧ rankL (mk 0 0 0 1 0 0) = 20 ∧
    rankL (mk 1 0 0 0 0 1) = 35 ∧ ∀ (t : ℤ) (μ : Wt), rankL (twist t μ) = rankL μ :=
  sec_2_1_ranks_proof

/-- Section 2.1 (duality): the paper's formula for `(𝒮^λ)^∨` is `-w₀^{A₅}(λ)` for every weight `λ`,
and `(𝒮^{ω₁})^∨ = 𝒮^{ω₆}(-1)`, `(𝒮^{ω₆})^∨ = 𝒮^{ω₁}(-1)`, `(𝒮^{ω₄}(-1))^∨ = 𝒮^{ω₄}(-2)`. -/
theorem sec_2_1_dual :
    (∀ lam : Wt, dualL lam = -(w0L lam)) ∧
    dualL (mk 1 0 0 0 0 0) = mk 0 (-1) 0 0 0 1 ∧ dualL (mk 0 0 0 0 0 1) = mk 1 (-1) 0 0 0 0 ∧
    dualL (mk 0 (-1) 0 1 0 0) = mk 0 (-2) 0 1 0 0 :=
  sec_2_1_dual_proof

/-- Section 2.1: `𝒮^{ω₁} ⊗ 𝒮^{ω₆} ≅ 𝒮^{ω₁+ω₆} ⊕ 𝒪_X(1)`. -/
theorem sec_2_1_tensor_w1_w6 :
    (tensorMinuscule (mk 1 0 0 0 0 0) (mk 0 0 0 0 0 1)).Perm [mk 1 0 0 0 0 1, mk 0 1 0 0 0 0] :=
  sec_2_1_tensor_w1_w6_proof

/-! ## Section 2.2: the fundamental monads -/

/-- Proposition 2.1 (ranks): `gr(V(ω₁) ⊗ 𝒪_X)` and `gr(V(ω₆) ⊗ 𝒪_X)` have ranks `6 + 15 + 6 = 27`
`= dim V(ω₁) = dim V(ω₆)`, and `gr(V(ω₂) ⊗ 𝒪_X)` has ranks `1 + 20 + (35 + 1) + 20 + 1 = 78
= dim V(ω₂)`; `H⁰(M₂)` has rank `79 - 22 - 22 = 35 = rk 𝒮^{ω₁+ω₆}`. -/
theorem prop_2_1_ranks :
    rankL (mk 1 (-1) 0 0 0 0) + rankL (mk 0 (-1) 0 0 1 0) + rankL (mk 1 0 0 0 0 0) =
      dimE6 (mk 1 0 0 0 0 0) ∧
    rankL (mk 0 (-1) 0 0 0 1) + rankL (mk 0 (-1) 1 0 0 0) + rankL (mk 0 0 0 0 0 1) =
      dimE6 (mk 0 0 0 0 0 1) ∧
    rankL (mk 0 (-1) 0 0 0 0) + rankL (mk 0 (-2) 0 1 0 0) +
        (rankL (mk 1 (-1) 0 0 0 1) + rankL (mk 0 0 0 0 0 0)) + rankL (mk 0 (-1) 0 1 0 0) +
        rankL (mk 0 1 0 0 0 0) = dimE6 (mk 0 1 0 0 0 0) ∧
    dimE6 (mk 0 1 0 0 0 0) + 1 - 22 - 22 = rankL (mk 1 (-1) 0 0 0 1) :=
  prop_2_1_ranks_proof

/-- Proposition 2.2 (ranks): `Λ²(𝒮^{ω₅}(-1)) = 𝒮^{ω₄+ω₆}(-2)` (`105`),
`Λ³ = 𝒮^{2ω₄}(-3) ⊕ 𝒮^{ω₃+2ω₆}(-2)` (`175 + 280 = 455`),
`Λ⁴ = 𝒮^{ω₁+3ω₆}(-2) ⊕ 𝒮^{ω₃+ω₄+ω₆}(-3)` (`315 + 1050 = 1365`): the ranks are `C(15, k)`. -/
theorem prop_2_2_ranks :
    rankL (mk 0 (-2) 0 1 0 1) = 105 ∧ (105 : ℚ) = Nat.choose 15 2 ∧
    rankL (mk 0 (-3) 0 2 0 0) = 175 ∧ rankL (mk 0 (-2) 1 0 0 2) = 280 ∧
      (175 + 280 : ℚ) = Nat.choose 15 3 ∧
    rankL (mk 1 (-2) 0 0 0 3) = 315 ∧ rankL (mk 0 (-3) 1 1 0 1) = 1050 ∧
      (315 + 1050 : ℚ) = Nat.choose 15 4 :=
  prop_2_2_ranks_proof

/-! ## Section 3.1: Lemma 3.1 (irreducible pairs), by the Borel–Weil–Bott computation -/

/-- Lemma 3.1(1): `Ext^•(𝒪_X(t), 𝒪_X) = 𝕜[0]` for `t = 0` and `0` for `1 ≤ t ≤ 10`. -/
theorem lemma_3_1_1 (t : Fin 11) :
    extIrr (.O, (t : ℤ)) (.O, 0) = if t = 0 then some [(0, 0)] else some [] :=
  lemma_3_1_1_proof t

/-- Lemma 3.1(2), with its `σ`-image: for `a ∈ {1, 2, 3}`, `0 ≤ t ≤ 10`:
`Ext^•(𝒮^{aω₁}(t), 𝒪_X) = 0`, and `Ext^•(𝒪_X(t), 𝒮^{aω₁})` is `V(aω₁)[0]` at `t = 0` and `0` for
`1 ≤ t ≤ 10`; likewise with `ω₆`. -/
theorem lemma_3_1_2 (a : Fin 3) (t : Fin 11) :
    extIrr (.S1 (a + 1), (t : ℤ)) (.O, 0) = some [] ∧
    extIrr (.S6 (a + 1), (t : ℤ)) (.O, 0) = some [] ∧
    extIrr (.O, (t : ℤ)) (.S1 (a + 1), 0) =
      (if t = 0 then some [(0, mk ((a : ℤ) + 1) 0 0 0 0 0)] else some []) ∧
    extIrr (.O, (t : ℤ)) (.S6 (a + 1), 0) =
      (if t = 0 then some [(0, mk 0 0 0 0 0 ((a : ℤ) + 1))] else some []) :=
  lemma_3_1_2_proof a t

/-- Lemma 3.1(3), with its `σ`-image: for `a, b ∈ {1, 2, 3}` and `0 ≤ t ≤ 10`,
`Ext^•(𝒮^{aω₁}(t), 𝒮^{bω₁})` vanishes except `Hom = V((b-a)ω₁)` (`t = 0`, `a ≤ b`),
`Ext⁶(𝒮^{3ω₁}(3), 𝒮^{3ω₁}) = 𝕜` and `Ext¹⁵(𝒮^{3ω₁}(8), 𝒮^{3ω₁}) = 𝕜`; likewise with `ω₆`. -/
theorem lemma_3_1_3 (a b : Fin 3) (t : Fin 11) :
    extIrr (.S1 (a + 1), (t : ℤ)) (.S1 (b + 1), 0) = lemma_3_1_3_expected (a + 1) (b + 1) t ∧
    extIrr (.S6 (a + 1), (t : ℤ)) (.S6 (b + 1), 0) =
      (lemma_3_1_3_expected (a + 1) (b + 1) t).map (List.map fun p => (p.1, sigma p.2)) :=
  lemma_3_1_3_proof a b t

/-- Lemma 3.1(4), with its `σ`-image: for `a, b ∈ {1, 2, 3}` and `0 ≤ t ≤ 10`,
`Ext^•(𝒮^{aω₁}(t), 𝒮^{bω₆})` vanishes except at `a = b = 3`, `t ∈ {2, 5, 6, 9}`, where it is `𝕜` in
degree `4, 10, 11, 17`; likewise with `ω₁ ↔ ω₆`. -/
theorem lemma_3_1_4 (a b : Fin 3) (t : Fin 11) :
    extIrr (.S1 (a + 1), (t : ℤ)) (.S6 (b + 1), 0) = lemma_3_1_4_expected (a + 1) (b + 1) t ∧
    extIrr (.S6 (a + 1), (t : ℤ)) (.S1 (b + 1), 0) = lemma_3_1_4_expected (a + 1) (b + 1) t :=
  lemma_3_1_4_proof a b t

/-- Lemma 3.1, negative twists, with `σ`-images: for `t ∈ {-2, -1}` and `a, b ∈ {1, 2, 3}`, every
nonzero `Ext^•(𝒮^{aω₁}(t), 𝒮^{bω₁})` and `Ext^•(𝒮^{aω₁}(t), 𝒮^{bω₆})` lies in degree `0`; and
`Ext^•(𝒮^{3ω₁}(-2), 𝒪_X)`, `Ext^•(𝒮^{3ω₁}(-1), 𝒪_X)`, `Ext^•(𝒮^{2ω₁}(-1), 𝒪_X)`,
`Ext^•(𝒮^{3ω₁}(-2), 𝒮^{bω₆})`, `Ext^•(𝒮^{3ω₁}(-1), 𝒮^{bω₆})`, `Ext^•(𝒮^{2ω₁}(-1), 𝒮^{bω₆})`
(`b = 1, 2, 3`) and `Ext^•(𝒮^{3ω₁}(-1), 𝒮^{ω₁})` vanish. -/
theorem lemma_3_1_neg :
    (∀ a b : Fin 3, ∀ t ∈ ([-2, -1] : List ℤ), ∀ K ∈ ([.S1 (b + 1), .S6 (b + 1)] : List Kind),
      (extIrr (.S1 (a + 1), t) (K, 0)).map (fun L => L.all fun p => p.1 = 0) = some true ∧
      (extIrr (.S6 (a + 1), t) (K.sigma, 0)).map (fun L => L.all fun p => p.1 = 0) = some true) ∧
    (∀ X ∈ ([(.S1 3, -2), (.S1 3, -1), (.S1 2, -1)] : List Obj),
      extIrr X (.O, 0) = some [] ∧ extIrr (X.1.sigma, X.2) (.O, 0) = some [] ∧
      ∀ b : Fin 3, extIrr X (.S6 (b + 1), 0) = some [] ∧
        extIrr (X.1.sigma, X.2) (.S1 (b + 1), 0) = some []) ∧
    extIrr (.S1 3, -1) (.S1 1, 0) = some [] ∧ extIrr (.S6 3, -1) (.S6 1, 0) = some [] :=
  lemma_3_1_neg_proof

/-! ## Sections 3.2–3.3 -/

/-- Lemma 3.2 (the Borel–Weil–Bott input printed in its proof):
`Ext^•(𝒮^{ω₄}(-1), 𝒪_X) = H^•(X, 𝒮^{ω₄}(-2)) = 𝕜[-1]`. -/
theorem lemma_3_2_bbw : extProfile [mk 0 (-2) 0 1 0 0] = some [(1, 0)] :=
  lemma_3_2_bbw_proof

/-- Lemma 3.3 (the Borel–Weil–Bott inputs at the critical twist `t = 1 - k`), with `σ`-images: for
`k = 1, 2, 3`, `Ext^•(𝒮^{kω₁}(1-k), 𝒪_X) = 0` and `Ext^•(𝒮^{kω₁}(1-k), 𝒪_X(1)) = V(kω₆)[0]`, of
dimensions `27, 351, 3003`. -/
theorem lemma_3_3_bbw (k : Fin 3) :
    extIrr (.S1 (k + 1), -(k : ℤ)) (.O, 0) = some [] ∧
    extIrr (.S1 (k + 1), -(k : ℤ)) (.O, 1) = some [(0, mk 0 0 0 0 0 ((k : ℤ) + 1))] ∧
    extIrr (.S6 (k + 1), -(k : ℤ)) (.O, 0) = some [] ∧
    extIrr (.S6 (k + 1), -(k : ℤ)) (.O, 1) = some [(0, mk ((k : ℤ) + 1) 0 0 0 0 0)] ∧
    dimE6 (mk 0 0 0 0 0 ((k : ℤ) + 1)) = ![(27 : ℚ), 351, 3003] k :=
  lemma_3_3_bbw_proof k

/-- Lemma 3.2 (graded Borel–Weil–Bott inputs): `Ext^•(gr T̃_X(t), 𝒪_X) = 0` for `1 ≤ t ≤ 9` and
`Ext^•(gr T̃_X(t), gr T̃_X) = 0` for `2 ≤ t ≤ 9` (all nine pairs of graded pieces). -/
theorem lemma_3_2_graded :
    (∀ d : Fin 9, extProfile (fromGrT (mk 0 0 0 0 0 0) ((d : ℤ) + 1)) = some []) ∧
    (∀ d : Fin 8, extProfile (grTgrT ((d : ℤ) + 2)) = some []) :=
  lemma_3_2_graded_proof

/-- Lemma 3.3 (graded Borel–Weil–Bott inputs), with `σ`-images, for `𝒮^{kω₁}`, `k = 1, 2, 3`:
`Ext^•(gr T̃_X(t), 𝒮^{kω₁}) = 0` for `1 ≤ t ≤ 10`; `Ext^•(𝒮^{kω₁}(t), gr T̃_X) = 0` for
`2 - k ≤ t ≤ 10`; and at the critical twist `t = 1 - k` the graded `Ext` is `V(kω₆)` in degrees `1` and
`0` (from `𝒮^{ω₄}(-1)` and `𝒪_X(1)`), the two terms that the connecting map of the proof cancels. -/
theorem lemma_3_3_graded (k : Fin 3) :
    (∀ d : Fin 10, extProfile (fromGrT (mk ((k : ℤ) + 1) 0 0 0 0 0) ((d : ℤ) + 1)) = some [] ∧
      extProfile (fromGrT (mk 0 0 0 0 0 ((k : ℤ) + 1)) ((d : ℤ) + 1)) = some []) ∧
    (∀ e : Fin 13, 1 - (k : ℤ) ≤ (e : ℤ) - 2 →
      extProfile (toGrT (mk ((k : ℤ) + 1) 0 0 0 0 0) ((e : ℤ) - 2)) = some [] ∧
      extProfile (toGrT (mk 0 0 0 0 0 ((k : ℤ) + 1)) ((e : ℤ) - 2)) = some []) ∧
    extProfile (toGrT (mk ((k : ℤ) + 1) 0 0 0 0 0) (-(k : ℤ))) =
      some [(1, mk 0 0 0 0 0 ((k : ℤ) + 1)), (0, mk 0 0 0 0 0 ((k : ℤ) + 1))] ∧
    extProfile (toGrT (mk 0 0 0 0 0 ((k : ℤ) + 1)) (-(k : ℤ))) =
      some [(1, mk ((k : ℤ) + 1) 0 0 0 0 0), (0, mk ((k : ℤ) + 1) 0 0 0 0 0)] :=
  lemma_3_3_graded_proof k

/-- Theorem 1.1(1) (combinatorial part): `σ` permutes the starting block `𝓑₀`, hence the
rectangular collection `𝓝`. -/
theorem thm_1_1_1_sigma_invariant :
    (B0.map Kind.sigma).Perm B0 ∧ (N66.map fun x => (x.1.sigma, x.2)).Perm N66 :=
  thm_1_1_1_sigma_invariant_proof

/-- Theorem 1.1(2) (combinatorial part): the printed ordering `𝓒₁` has `72` distinct objects: the
`6 × 11 = 66` objects of `𝓝` and the six rank-`56` bundles `𝒮^{3ω₁}(0,1,2)`, `𝒮^{3ω₆}(1,2,3)`. -/
theorem thm_1_1_2_objects : C1.length = 72 ∧ C1.Nodup ∧ C1.Perm (N66 ++ extras) :=
  thm_1_1_2_objects_proof

/-- Theorem 1.1(3) (combinatorial part): the blocks `𝓐'₀(0), 𝓐'₀(1), 𝓐'₀(2), 𝓑'₀(3), …, 𝓑'₀(10)` have
sizes `(8, 8, 8, 6⁸)`, and together they are the `72` distinct objects described in Theorem 1.1(3). -/
theorem thm_1_1_3_blocks :
    Lmin.map List.length = [8, 8, 8, 6, 6, 6, 6, 6, 6, 6, 6] ∧
    Lmin.flatten.Perm LminSpec ∧ LminSpec.Nodup :=
  thm_1_1_3_blocks_proof

/-- Proposition 3.4 and the discussion after Lemma 3.1 (exceptionality, irreducible pairs): in the
ordering `𝓒₁` and in the ordering `𝓛_min` (blocks in order), every backward pair of irreducible
objects has `Ext^• = 0` by the Borel–Weil–Bott computation (pairs with `T̃_X` are not covered). -/
theorem prop_3_4_irreducible_pairs :
    irreducibleBackwardVanish C1 ∧ irreducibleBackwardVanish Lmin.flatten :=
  prop_3_4_irreducible_pairs_proof

/-- Proposition 3.4 (the Borel–Weil–Bott inputs of the minimality argument), with
`U = 𝒮^{3ω₆}`, `V = 𝒮^{3ω₁}(-2)`: `RHom(U(3), U) = 𝕜[-6]`, `RHom(U(3), V) = 𝕜[-10]`,
`RHom(V(3), U) = 0`, `RHom(V(3), V) = 𝕜[-6]`, `RHom(U, V) = 𝕜[-4]`, and
`Hom(V, 𝒮^{2ω₁}(-1)) = V(ω₆)` (dimension `27`). -/
theorem prop_3_4_gram :
    extIrr (.S6 3, 3) (.S6 3, 0) = some [(6, 0)] ∧
    extIrr (.S6 3, 3) (.S1 3, -2) = some [(10, 0)] ∧
    extIrr (.S1 3, 1) (.S6 3, 0) = some [] ∧
    extIrr (.S1 3, 1) (.S1 3, -2) = some [(6, 0)] ∧
    extIrr (.S6 3, 0) (.S1 3, -2) = some [(4, 0)] ∧
    extIrr (.S1 3, -2) (.S1 2, -1) = some [(0, mk 0 0 0 0 0 1)] ∧ dimE6 (mk 0 0 0 0 0 1) = 27 :=
  prop_3_4_gram_proof

/-- Proposition 3.4: the quadratic form `x₁² + x₁x₂ + x₂²` of the Gram matrix `((1, 1), (0, 1))` is
positive definite. -/
theorem prop_3_4_pos_def (x₁ x₂ : ℤ) (h : x₁ ≠ 0 ∨ x₂ ≠ 0) :
    0 < x₁ * 1 * x₁ + x₁ * 1 * x₂ + x₂ * 0 * x₁ + x₂ * 1 * x₂ :=
  prop_3_4_pos_def_proof x₁ x₂ h

/-! ## Section 4: fullness -/

/-- Proposition 4.1(1) (connectedness of `Y_s`): `H^•(X, Λ^j(𝒮^{ω₁∨})) = 0` for `1 ≤ j ≤ 6`. -/
theorem prop_4_1_koszul_acyclic : ∀ L ∈ lamDual.drop 1, bbw L = .singular :=
  prop_4_1_koszul_acyclic_proof

/-- Proposition 4.1(3): the three families have `51`, `91` and `132` distinct weights, and `153`
together. -/
theorem prop_4_1_targets :
    KO.dedup.length = 51 ∧ KU.dedup.length = 91 ∧ KT.dedup.length = 132 ∧
    (KO ++ KU ++ KT).dedup.length = 153 :=
  prop_4_1_targets_proof

/-- Appendix A (the table): it has `352` rows with distinct weights, each Levi-dominant; every printed
rank is the rank `rankL` of its weight; the rows marked as targets are exactly the `153` target
bundles of Proposition 4.1(3); and Round `0` has `81` rows. -/
theorem appA_table :
    certTable.length = 352 ∧ (certTable.map CertRow.wt).Nodup ∧
    (∀ r ∈ certTable, LDom r.wt = true ∧ rankL r.wt = r.rank) ∧
    ((certTable.filter CertRow.target).map CertRow.wt).Perm (KO ++ KU ++ KT).dedup ∧
    (certTable.filter fun r => r.round = 0).length = 81 :=
  appA_table_proof

/-- Appendix A (the deduction rules): of the 352 rows, the rules of 305 can be checked with the
minuscule tensor rule — the 61 seeds, the 10 `T̃`-rows, the 10 `M₂`-rows, the 96 rows `Filt(V(ω_n) x μ)`,
the 78 rows `Monad(M₁ x μ)`, `Monad(M₆ x μ)` and the 50 rows `Monad(L2(M₁) x μ)`, `Monad(L2(M₆) x μ)` —
and all 305 pass (see `checkRow`); the 3 end-term rows and the 44 Cayley-plane rows are not checked
here. -/
theorem appA_rule_checks :
    checkResults.count (some true) = 305 ∧ checkResults.count none = 47 ∧
    some false ∉ checkResults :=
  appA_rule_checks_proof

/-! ## Section 5: the residual category -/

/-- Lemma 5.1 and Theorem 1.2(1) (the Borel–Weil–Bott inputs), with `E = 𝒮^{3ω₁}(-1)`: for
`0 ≤ t ≤ 10` and `a ∈ {1, 2}`, `Ext^•(𝒪_X(t), E)`, `Ext^•(𝒮^{aω₁}(t), E)`, `Ext^•(𝒮^{aω₆}(t), E)`
vanish, likewise for `F = 𝒮^{3ω₆}(-1)` (the `σ`-images); and `Ext^•(E, F) = Ext^•(F, E) = 0`. -/
theorem lemma_5_1_bbw :
    (∀ t : Fin 11, ∀ K ∈ ([.O, .S1 1, .S6 1, .S1 2, .S6 2] : List Kind),
      extIrr (K, (t : ℤ)) (.S1 3, -1) = some [] ∧ extIrr (K, (t : ℤ)) (.S6 3, -1) = some []) ∧
    extIrr (.S1 3, -1) (.S6 3, -1) = some [] ∧ extIrr (.S6 3, -1) (.S1 3, -1) = some [] :=
  lemma_5_1_bbw_proof

/-- Lemma 5.1 (graded Borel–Weil–Bott inputs): `Ext^•(gr T̃_X(t), E) = Ext^•(gr T̃_X(t), F) = 0` for
`0 ≤ t ≤ 10`, `E = 𝒮^{3ω₁}(-1)`, `F = 𝒮^{3ω₆}(-1)`. -/
theorem lemma_5_1_graded (d : Fin 11) :
    extProfile (fromGrT (mk 3 0 0 0 0 0) ((d : ℤ) + 1)) = some [] ∧
    extProfile (fromGrT (mk 0 0 0 0 0 3) ((d : ℤ) + 1)) = some [] :=
  lemma_5_1_graded_proof d

/-- Proposition 5.3 (the table, `0 ≤ k ≤ 11`), computed by the Borel–Weil–Bott computation for all
`k` (the paper uses Serre duality at `k = 11`), with the `σ`-images (`E ↔ F`). -/
theorem prop_5_3_table (k : Fin 12) :
    extIrr (.S1 3, (k : ℤ)) (.S1 3, 0) = (prop_5_3_expected k).1 ∧
    extIrr (.S6 3, (k : ℤ)) (.S1 3, 0) = (prop_5_3_expected k).2 ∧
    extIrr (.S6 3, (k : ℤ)) (.S6 3, 0) =
      (prop_5_3_expected k).1.map (List.map fun p => (p.1, sigma p.2)) ∧
    extIrr (.S1 3, (k : ℤ)) (.S6 3, 0) = (prop_5_3_expected k).2 :=
  prop_5_3_table_proof k

/-- Proposition 5.4 (the Borel–Weil–Bott inputs), with `E = 𝒮^{3ω₁}(-1)`: `Ext^•(E, B) = 0` for the
irreducible `B ∈ {𝒪_X, 𝒮^{ω₁}, 𝒮^{ω₆}, 𝒮^{2ω₆}}`; `Ext^•(E, 𝒮^{2ω₁}) = V(ω₆)[0]`;
`Ext^•(𝒮^{2ω₆}, 𝒮^{3ω₁}) = 0`; `Hom(𝒮^{2ω₁}, 𝒮^{3ω₁}) = V(ω₁)`;
`Ext^•(E, 𝒮^{3ω₁}) = (V(ω₁+ω₆) ⊕ V(ω₂))[0]`; and `27 · 27 = 650 + 78 + 1`, i.e.
`dim V(ω₁) · dim V(ω₆) = dim V(ω₁+ω₆) + dim V(ω₂) + 1`. -/
theorem prop_5_4_bbw :
    (∀ K ∈ ([.O, .S1 1, .S6 1, .S6 2] : List Kind), extIrr (.S1 3, -1) (K, 0) = some []) ∧
    extIrr (.S1 3, -1) (.S1 2, 0) = some [(0, mk 0 0 0 0 0 1)] ∧
    extIrr (.S6 2, 0) (.S1 3, 0) = some [] ∧
    extIrr (.S1 2, 0) (.S1 3, 0) = some [(0, mk 1 0 0 0 0 0)] ∧
    extIrr (.S1 3, -1) (.S1 3, 0) = some [(0, mk 1 0 0 0 0 1), (0, mk 0 1 0 0 0 0)] ∧
    dimE6 (mk 1 0 0 0 0 0) * dimE6 (mk 0 0 0 0 0 1) =
      dimE6 (mk 1 0 0 0 0 1) + dimE6 (mk 0 1 0 0 0 0) + 1 ∧
    dimE6 (mk 1 0 0 0 0 1) = 650 ∧ dimE6 (mk 0 1 0 0 0 0) = 78 :=
  prop_5_4_bbw_proof

/-- Theorem 1.2(2), the deduction of the functor identities (Lemma 5.2's `𝕊_𝓡 ≅ τ_𝓡^{-11}[21]`
and Theorem 5.6's `τ_𝓡⁶ ≅ σ^*[11]`, `σ^{*2} ≅ id` give the rest), in any group of autoequivalences
up to isomorphism in which the shift commutes with every element: `τ ≅ 𝕊[1]`, `τ¹² ≅ [22]`,
`𝕊⁶ ≅ σ^*[5]`, `𝕊¹² ≅ [10]`. -/
theorem thm_1_2_2_functor_identities {G : Type*} [Group G] (τ S σ sh : G)
    (hsh : ∀ g : G, Commute sh g) (hS : S = τ ^ (-11 : ℤ) * sh ^ (21 : ℤ))
    (h6 : τ ^ 6 = σ * sh ^ 11) (hσ : σ ^ 2 = 1) :
    τ = S * sh ∧ τ ^ 12 = sh ^ 22 ∧ S ^ 6 = σ * sh ^ 5 ∧ S ^ 12 = sh ^ 10 :=
  thm_1_2_2_functor_identities_proof τ S σ sh hsh hS h6 hσ

end E6P2
