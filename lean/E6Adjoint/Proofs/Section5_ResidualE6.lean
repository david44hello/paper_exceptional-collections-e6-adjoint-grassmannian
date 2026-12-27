-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Proofs.Section5_Periodicity

@[expose] public section

/-!
# Section 5 (Part II) of the paper: Theorem 5.6 & Complete Headline Theorem 1.2(1)–(3)

Proves the conditional `MainStatements.Theorem_1_2_Statement`. The tilting
equivalence and rigidity inputs are in `PrintedInputsThm12`. The construction
of a geometric instance of that structure remains open.

1. **Serre-duality Yoneda non-degeneracy (`serre_pairing_nonzero`):** proves directly from
   `serreR.duality` + `serreR.natural_right` that BOTH length-2 Yoneda pairings
   `(F₃, E₁, F₄)` and `(E₁, F₄, E₂)` are non-degenerate.
2. **Four explicit derived-level mutations (`M, Q₂, Q₆, R₄`) & bipartite `E₆` tilting collection
   `T_col = (T₁, …, T₆)`:** proves `T_col` is a full strong exceptional collection in `ℛ` with
   `End_ℛ(⨁ T_col) ≃ₐ[k] PathAlgebra k E6Bipartite` (via `end_biproduct_iso_pathAlgebra_E6`)
   and exact `k`-linear triangulated equivalence `ℛ ≃ DbE6 k`.
3. **Natural isomorphisms of the given functors on `ℛ`:** proves `Ψ = τ_ℛ ∘ 𝕊_ℛ⁻¹[-1]`, `Φ = 𝕊_ℛ⁶[-5] ∘ σ_ℛ`,
   and `Ξ = σ_ℛ²` fix every tilting summand `T₁, …, T₆` up to isomorphism (`equiv_preserves_unique_cone`,
   `equiv_preserves_unique_fib`), invokes `[RZ03]`/`[Yek99]` + our proved pure-algebra theorem
   `e6PathAlgebra_aut_inner` to conclude `Ψ ≅ 𝟭`, `Φ ≅ 𝟭`, `Ξ ≅ 𝟭`, and derives all five natural
   isomorphisms:
   `τ_ℛ ≅ 𝕊_ℛ[1]`, `τ_ℛ⁶ ≅ σ_ℛ[11]`, `τ_ℛ¹² ≅ [22]`, `𝕊_ℛ⁶ ≅ σ_ℛ[5]`, `𝕊_ℛ¹² ≅ [10]`.
4. **Headline Theorem 1.2 (`theorem_1_2`):** discharges `Theorem_1_2_Statement` verbatim!
-/

noncomputable section

set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Pretriangulated
open scoped ZeroObject
open E6Adjoint.Triangulated E6Adjoint.TriangulatedCalculus E6Adjoint.Bundles
open E6Adjoint.GroupScheme E6Adjoint.Geometry E6Adjoint.MainStatements
open E6Adjoint.Combinatorics E6Adjoint.Pinning E6Adjoint.Section5Pinning
open E6Adjoint.Derived E6Adjoint.Derived.PathAlgebra
open E6Adjoint.Proofs.Section3 E6Adjoint.Proofs.Section4 E6Adjoint.Proofs.Section5

namespace E6Adjoint.Proofs.Section5

universe u

section ResidualE6Helpers

variable {k : Type u} [Field k] {𝒞 : Type*} [Category 𝒞]
  [HasZeroObject 𝒞] [HasShift 𝒞 ℤ] [Preadditive 𝒞]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞] [Linear k 𝒞]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Linear k]

/-- Compact specification that `Ext^•(X, Y) = k[-d]` (1-dimensional in degree `d`, zero in all other degrees). -/
def ExtSingle (k : Type u) [Field k] {𝒞 : Type*} [Category 𝒞] [HasShift 𝒞 ℤ]
    [Preadditive 𝒞] [Linear k 𝒞] (X Y : 𝒞) (d : ℤ) : Prop :=
  Nonempty ((X ⟶ Y⟦d⟧) ≃ₗ[k] k) ∧ ∀ p : ℤ, p ≠ d → Subsingleton (X ⟶ Y⟦p⟧)

lemma extSingle_of_iso_left {X X' Y : 𝒞} {d : ℤ} (e : X ≅ X') (h : ExtSingle k X Y d) :
    ExtSingle k X' Y d :=
  ⟨⟨(extEquiv_of_isos (k := k) e (Iso.refl Y) d).symm.trans h.1.some⟩,
   fun p hp => (extEquiv_of_isos (k := k) e (Iso.refl Y) p).symm.toEquiv.subsingleton_congr.mpr (h.2 p hp)⟩

lemma extSingle_of_iso_right {X Y Y' : 𝒞} {d : ℤ} (e : Y ≅ Y') (h : ExtSingle k X Y d) :
    ExtSingle k X Y' d :=
  ⟨⟨(extEquiv_of_isos (k := k) (Iso.refl X) e d).symm.trans h.1.some⟩,
   fun p hp => (extEquiv_of_isos (k := k) (Iso.refl X) e p).symm.toEquiv.subsingleton_congr.mpr (h.2 p hp)⟩

lemma extSingle_shift_right {X Y : 𝒞} {d s : ℤ} (h : ExtSingle k X Y d) :
    ExtSingle k X (Y⟦s⟧) (d - s) := by
  let eSh : ∀ p : ℤ, (X ⟶ (Y⟦s⟧)⟦p⟧) ≃ₗ[k] (X ⟶ Y⟦s + p⟧) := fun p =>
    { toFun := fun f => f ≫ (shiftFunctorAdd' 𝒞 s p (s + p) rfl).inv.app Y
      invFun := fun g => g ≫ (shiftFunctorAdd' 𝒞 s p (s + p) rfl).hom.app Y
      left_inv := fun f => by simp [Category.assoc]
      right_inv := fun g => by simp [Category.assoc]
      map_add' := fun f g => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun r f => Linear.smul_comp _ _ _ r f _ }
  refine ⟨?_, fun p hp => (eSh p).toEquiv.subsingleton_congr.mpr (h.2 (s + p) (by omega))⟩
  have heq : s + (d - s) = d := by omega
  let e0 : (X ⟶ (Y⟦s⟧)⟦d - s⟧) ≃ₗ[k] (X ⟶ Y⟦d⟧) :=
    { toFun := fun f => f ≫ (shiftFunctorAdd' 𝒞 s (d - s) d heq).inv.app Y
      invFun := fun g => g ≫ (shiftFunctorAdd' 𝒞 s (d - s) d heq).hom.app Y
      left_inv := fun f => by simp [Category.assoc]
      right_inv := fun g => by simp [Category.assoc]
      map_add' := fun f g => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun r f => Linear.smul_comp _ _ _ r f _ }
  exact ⟨e0.trans h.1.some⟩

lemma extSingle_shift_left {X Y : 𝒞} {d s : ℤ} (h : ExtSingle k X Y d) :
    ExtSingle k (X⟦s⟧) Y (d + s) := by
  let eSh : ∀ p : ℤ, (X⟦s⟧ ⟶ Y⟦p⟧) ≃ₗ[k] (X ⟶ Y⟦p - s⟧) := fun p =>
    let eMap : (X⟦s⟧ ⟶ Y⟦p⟧) ≃ₗ[k] ((X⟦s⟧)⟦(-s)⟧ ⟶ (Y⟦p⟧)⟦(-s)⟧) :=
      { toFun := (shiftFunctor 𝒞 (-s)).map
        invFun := (shiftFunctor 𝒞 (-s)).preimage
        left_inv := fun f => (shiftFunctor 𝒞 (-s)).preimage_map f
        right_inv := fun g => (shiftFunctor 𝒞 (-s)).map_preimage g
        map_add' := fun f g => (shiftFunctor 𝒞 (-s)).map_add
        map_smul' := fun r f => (shiftFunctor 𝒞 (-s)).map_smul r f }
    let eL : (X⟦s⟧)⟦(-s)⟧ ≅ X := (shiftFunctorCompIsoId 𝒞 s (-s) (by omega)).app X
    let eR : (Y⟦p⟧)⟦(-s)⟧ ≅ Y⟦p - s⟧ := (shiftFunctorAdd' 𝒞 p (-s) (p - s) (by omega)).symm.app Y
    let eIso : ((X⟦s⟧)⟦(-s)⟧ ⟶ (Y⟦p⟧)⟦(-s)⟧) ≃ₗ[k] (X ⟶ Y⟦p - s⟧) :=
      { toFun := fun g => eL.inv ≫ g ≫ eR.hom
        invFun := fun h => eL.hom ≫ h ≫ eR.inv
        left_inv := fun g => by simp [Category.assoc]
        right_inv := fun h => by simp [Category.assoc]
        map_add' := fun g₁ g₂ => by simp [Preadditive.add_comp, Preadditive.comp_add]
        map_smul' := fun r g => by simp [Linear.smul_comp, Linear.comp_smul] }
    eMap.trans eIso
  refine ⟨?_, fun p hp => (eSh p).toEquiv.subsingleton_congr.mpr (h.2 (p - s) (by omega))⟩
  have heq : (d + s) - s = d := by omega
  exact ⟨(eSh (d + s)).trans (by rw [heq]; exact h.1.some)⟩

lemma extSingle_hom0_equiv {X Y : 𝒞} (h : ExtSingle k X Y 0) :
    Nonempty ((X ⟶ Y) ≃ₗ[k] k) := by
  let e0 : (X ⟶ Y) ≃ₗ[k] (X ⟶ Y⟦(0 : ℤ)⟧) :=
    { toFun := fun f => f ≫ (shiftFunctorZero 𝒞 ℤ).inv.app Y
      invFun := fun g => g ≫ (shiftFunctorZero 𝒞 ℤ).hom.app Y
      left_inv := fun f => by simp [Category.assoc]
      right_inv := fun g => by simp [Category.assoc]
      map_add' := fun f g => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun r f => Linear.smul_comp _ _ _ r f _ }
  exact ⟨e0.trans h.1.some⟩

lemma isExceptional_of_extSingle0 {X : 𝒞} (h : ExtSingle k X X 0) : IsExceptional k X :=
  ⟨extSingle_hom0_equiv h, h.2⟩

lemma extSingle0_of_isExceptional {X : 𝒞} (h : IsExceptional k X) : ExtSingle k X X 0 := by
  let e0 : (X ⟶ X⟦(0 : ℤ)⟧) ≃ₗ[k] (X ⟶ X) :=
    { toFun := fun g => g ≫ (shiftFunctorZero 𝒞 ℤ).hom.app X
      invFun := fun f => f ≫ (shiftFunctorZero 𝒞 ℤ).inv.app X
      left_inv := fun g => by simp [Category.assoc]
      right_inv := fun f => by simp [Category.assoc]
      map_add' := fun f g => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun r f => Linear.smul_comp _ _ _ r f _ }
  exact ⟨⟨e0.trans h.1.some⟩, h.2⟩

/-- Any nonzero `k`-linear map between 1-dimensional `k`-vector spaces is bijective. -/
lemma bijective_of_nonzero_1dim {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (eV : V ≃ₗ[k] k) (eW : W ≃ₗ[k] k)
    (f : V →ₗ[k] W) (hne : ∃ v : V, f v ≠ 0) : Function.Bijective f := by
  let φ : k →ₗ[k] k := eW.toLinearMap.comp (f.comp eV.symm.toLinearMap)
  have hφ1 : φ 1 ≠ 0 := by
    intro h0
    rcases hne with ⟨v, hv⟩
    apply hv; apply eW.injective
    have h1 : φ (eV v) = eV v • φ 1 := by
      conv_lhs => rw [show eV v = (eV v) • (1 : k) by simp]
      exact map_smul φ (eV v) 1
    rw [h0, smul_zero] at h1
    simpa [φ] using h1
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun x y hxy => ?_, fun y => ⟨y * (φ 1)⁻¹, ?_⟩⟩
    · have hx : φ x = x * φ 1 := by
        conv_lhs => rw [show x = x • (1 : k) by simp]
        rw [map_smul, smul_eq_mul]
      have hy : φ y = y * φ 1 := by
        conv_lhs => rw [show y = y • (1 : k) by simp]
        rw [map_smul, smul_eq_mul]
      rw [hx, hy] at hxy; exact mul_right_cancel₀ hφ1 hxy
    · conv_lhs => rw [show y * (φ 1)⁻¹ = (y * (φ 1)⁻¹) • (1 : k) by simp]
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hφ1, mul_one]
  have heq : (f : V → W) = eW.symm ∘ φ ∘ eV := by ext v; simp [φ]
  rw [heq]; exact eW.symm.bijective.comp (hφ_bij.comp eV.bijective)

/-- **Serre-Duality Yoneda Non-Degeneracy (Theorem 5.6 of the paper):**
If `𝕊(X) ≅ Z`, `(X ⟶ Y) ≃ₗ[k] k`, and `(Y ⟶ Z) ≃ₗ[k] k`, then for ANY nonzero `u : X ⟶ Y`
and ANY nonzero `v : Y ⟶ Z`, their composition `u ≫ v : X ⟶ Z` is NONZERO! -/
lemma serre_pairing_nonzero (serre : SerreFunctorData k 𝒞)
    {X Y Z : 𝒞} (eS : serre.equiv.functor.obj X ≅ Z)
    (eXY : (X ⟶ Y) ≃ₗ[k] k) (eYZ : (Y ⟶ Z) ≃ₗ[k] k)
    {u : X ⟶ Y} (hu : u ≠ 0) {v : Y ⟶ Z} (hv : v ≠ 0) :
    u ≫ v ≠ 0 := by
  intro huv0
  have hDual_ne : serre.duality X Y u ≠ 0 := fun h0 =>
    hu ((serre.duality X Y).injective (h0.trans (map_zero _).symm))
  have hv_gen : ∀ g : Y ⟶ serre.equiv.functor.obj X, ∃ c : k, g = c • (v ≫ eS.inv) := by
    intro g
    have hv1 : eYZ v ≠ 0 := fun h0 => hv (eYZ.injective (h0.trans (map_zero eYZ).symm))
    refine ⟨eYZ (g ≫ eS.hom) * (eYZ v)⁻¹, ?_⟩
    apply (cancel_mono eS.hom).mp
    rw [Linear.smul_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply eYZ.injective
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv1, mul_one]
  apply hDual_ne
  apply LinearMap.ext
  intro g
  obtain ⟨c, rfl⟩ := hv_gen g
  rw [map_smul, LinearMap.zero_apply]
  have hnat := serre.natural_right v u eS.inv
  rw [huv0, map_zero, LinearMap.zero_apply] at hnat
  rw [← hnat, smul_zero]

/-- **Right-side cone vanishing from nonzero 1-dim map (clean 15-line direct LES proof!):**
In `T : A →[α] B → C → A[1]`, if `Ext^•(W, A) = k[-d]`, `Ext^•(W, B) = k[-d]`, and there exists
`u : W ⟶ A⟦d⟧` with `u ≫ α⟦d⟧' ≠ 0`, then `ExtVanish W C`! -/
lemma extVanish_cone_right_of_nonzero {W : 𝒞} {T : Triangle 𝒞} (hT : T ∈ distTriang 𝒞)
    (d : ℤ) (hA : ExtSingle k W T.obj₁ d) (hB : ExtSingle k W T.obj₂ d)
    (hNe : ∃ u : W ⟶ T.obj₁⟦d⟧, u ≫ T.mor₁⟦d⟧' ≠ 0) :
    ExtVanish W T.obj₃ := by
  let fLin : (W ⟶ T.obj₁⟦d⟧) →ₗ[k] (W ⟶ T.obj₂⟦d⟧) :=
    { toFun := fun u => u ≫ ((Triangle.shiftFunctor 𝒞 d).obj T).mor₁
      map_add' := fun u₁ u₂ => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun r u => Linear.smul_comp _ _ _ r u _ }
  have hf_ne : ∃ u, fLin u ≠ 0 := by
    rcases hNe with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    change u ≫ (d.negOnePow • (T.mor₁⟦d⟧')) ≠ 0
    rw [Linear.comp_units_smul]
    intro h0
    rcases Int.units_eq_one_or d.negOnePow with h1 | hm1
    · rw [h1, one_smul] at h0; exact hu h0
    · rw [hm1, Units.neg_smul, one_smul, neg_eq_zero] at h0; exact hu h0
  have hf_bij : Function.Bijective fLin := bijective_of_nonzero_1dim hA.1.some hB.1.some fLin hf_ne
  refine extVanish_iff_forall_eq_zero.mpr fun p g => ?_
  have hTp := Triangle.shift_distinguished T hT p
  by_cases hpd : p = d
  · subst p
    have hg3 : g ≫ ((Triangle.shiftFunctor 𝒞 d).obj T).mor₃ = 0 := by
      have h0 : (g ≫ ((Triangle.shiftFunctor 𝒞 d).obj T).mor₃) ≫
          (shiftFunctorAdd 𝒞 d 1).inv.app T.obj₁ = 0 :=
        @Subsingleton.elim _ (hA.2 (d + 1) (by omega)) _ 0
      exact (cancel_mono ((shiftFunctorAdd 𝒞 d 1).inv.app T.obj₁)).mp (by simpa using h0)
    obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₃ _ hTp g hg3
    obtain ⟨x, hx⟩ := hf_bij.2 y
    rw [hy, ← hx]
    exact (Category.assoc _ _ _).trans
      ((congrArg (x ≫ ·) (comp_distTriang_mor_zero₁₂ _ hTp)).trans comp_zero)
  · by_cases hpdm : p = d - 1
    · subst p
      have hcomp31 := comp_distTriang_mor_zero₃₁ _ hTp
      let iso1 : T.obj₁⟦d - 1⟧⟦(1 : ℤ)⟧ ≅ T.obj₁⟦d⟧ := (shiftFunctorAdd' 𝒞 (d - 1) 1 d (by omega)).symm.app T.obj₁
      let iso2 : T.obj₂⟦d - 1⟧⟦(1 : ℤ)⟧ ≅ T.obj₂⟦d⟧ := (shiftFunctorAdd' 𝒞 (d - 1) 1 d (by omega)).symm.app T.obj₂
      have hNat1 : iso1.inv ≫ (T⟦d - 1⟧).mor₁⟦(1 : ℤ)⟧' ≫ iso2.hom =
          -(T⟦d⟧).mor₁ := by
        have hnat := ((shiftFunctorAdd' 𝒞 (d - 1) 1 d (by omega)).inv.naturality T.mor₁)
        change (shiftFunctorAdd' 𝒞 (d - 1) 1 d (by omega)).hom.app T.obj₁ ≫
          ((d - 1).negOnePow • (T.mor₁⟦d - 1⟧'))⟦(1 : ℤ)⟧' ≫
          (shiftFunctorAdd' 𝒞 (d - 1) 1 d (by omega)).inv.app T.obj₂ =
          -(d.negOnePow • (T.mor₁⟦d⟧'))
        have hmap_u : ∀ (u : ℤˣ) (f : T.obj₁⟦d - 1⟧ ⟶ T.obj₂⟦d - 1⟧),
            (u • f)⟦(1 : ℤ)⟧' = u • (f⟦(1 : ℤ)⟧') := fun u f => by
          rcases Int.units_eq_one_or u with rfl | rfl
          · simp
          · simp [Units.neg_smul]
        rw [hmap_u, Linear.units_smul_comp, Linear.comp_units_smul]
        have hnat' : (shiftFunctorAdd' 𝒞 (d - 1) 1 d (by omega)).hom.app T.obj₁ ≫
            (T.mor₁⟦d - 1⟧')⟦(1 : ℤ)⟧' ≫
            (shiftFunctorAdd' 𝒞 (d - 1) 1 d (by omega)).inv.app T.obj₂ = T.mor₁⟦d⟧' := by
          change (shiftFunctorAdd' 𝒞 (d - 1) 1 d (by omega)).hom.app T.obj₁ ≫
            (shiftFunctor 𝒞 (d - 1) ⋙ shiftFunctor 𝒞 1).map T.mor₁ ≫
            (shiftFunctorAdd' 𝒞 (d - 1) 1 d (by omega)).inv.app T.obj₂ = T.mor₁⟦d⟧'
          rw [hnat, ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
        rw [hnat']
        have hpow : (d - 1).negOnePow = -(d.negOnePow) := by
          have : d = (d - 1) + 1 := by omega
          conv_rhs => rw [this, Int.negOnePow_add, Int.negOnePow_one, mul_neg_one, neg_neg]
        rw [hpow, Units.neg_smul]
      have hzero : fLin (g ≫ (T⟦d - 1⟧).mor₃ ≫ iso1.hom) = 0 := by
        dsimp only [fLin, LinearMap.coe_mk, AddHom.coe_mk]
        have hneg : -((g ≫ (T⟦d - 1⟧).mor₃ ≫ iso1.hom) ≫
            (T⟦d⟧).mor₁) = 0 := by
          rw [← Preadditive.comp_neg, ← hNat1]
          simp only [Category.assoc]
          rw [← Category.assoc iso1.hom iso1.inv, Iso.hom_inv_id, Category.id_comp,
            ← Category.assoc (T⟦d - 1⟧).mor₃, hcomp31, zero_comp, comp_zero]
        exact neg_eq_zero.mp hneg
      have hg3 : g ≫ ((Triangle.shiftFunctor 𝒞 (d - 1)).obj T).mor₃ = 0 := by
        have h1 := hf_bij.1 (hzero.trans (map_zero fLin).symm)
        exact (cancel_mono iso1.hom).mp (by simpa [Category.assoc] using h1)
      obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₃ _ hTp g hg3
      have hy0 : y = 0 := @Subsingleton.elim _ (hB.2 (d - 1) (by omega)) y 0
      rw [hy, hy0, zero_comp]
    · have hg3 : g ≫ ((Triangle.shiftFunctor 𝒞 p).obj T).mor₃ = 0 := by
        have h0 : (g ≫ ((Triangle.shiftFunctor 𝒞 p).obj T).mor₃) ≫
            (shiftFunctorAdd 𝒞 p 1).inv.app T.obj₁ = 0 :=
          @Subsingleton.elim _ (hA.2 (p + 1) (by omega)) _ 0
        exact (cancel_mono ((shiftFunctorAdd 𝒞 p 1).inv.app T.obj₁)).mp (by simpa using h0)
      obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₃ _ hTp g hg3
      have hy0 : y = 0 := @Subsingleton.elim _ (hB.2 p hpd) y 0
      rw [hy, hy0, zero_comp]

/-- **Left-side cone vanishing from nonzero 1-dim map (exact contravariant dual!):**
In `T : A →[α] B → C → A[1]`, if `Ext^•(A, W) = k[-d]`, `Ext^•(B, W) = k[-d]`, and there exists
`v : B ⟶ W⟦d⟧` with `α ≫ v ≠ 0`, then `ExtVanish C W`! -/
lemma extVanish_cone_left_of_nonzero {W : 𝒞} {T : Triangle 𝒞} (hT : T ∈ distTriang 𝒞)
    (d : ℤ) (hA : ExtSingle k T.obj₁ W d) (hB : ExtSingle k T.obj₂ W d)
    (hNe : ∃ v : T.obj₂ ⟶ W⟦d⟧, T.mor₁ ≫ v ≠ 0) :
    ExtVanish T.obj₃ W := by
  let fLin : (T.obj₂ ⟶ W⟦d⟧) →ₗ[k] (T.obj₁ ⟶ W⟦d⟧) :=
    { toFun := fun v => T.mor₁ ≫ v
      map_add' := fun v₁ v₂ => Preadditive.comp_add _ _ _ _ _ _
      map_smul' := fun r v => Linear.comp_smul _ _ _ _ r v }
  have hf_bij : Function.Bijective fLin := bijective_of_nonzero_1dim hB.1.some hA.1.some fLin hNe
  refine extVanish_iff_forall_eq_zero.mpr fun p g => ?_
  by_cases hpd : p = d
  · subst p
    have hg2 : T.mor₂ ≫ g = 0 := by
      have h1 : T.mor₁ ≫ (T.mor₂ ≫ g) = 0 := by
        rw [← Category.assoc, comp_distTriang_mor_zero₁₂ T hT, zero_comp]
      exact hf_bij.1 (h1.trans (map_zero fLin).symm)
    obtain ⟨u, hu⟩ := Triangle.yoneda_exact₃ T hT g hg2
    have hu0 : u = 0 := by
      have hSub := (extSingle_shift_left (s := 1) hA).2 d (by omega)
      exact @Subsingleton.elim _ hSub u 0
    rw [hu, hu0, comp_zero]
  · have hg2 : T.mor₂ ≫ g = 0 := @Subsingleton.elim _ (hB.2 p hpd) _ 0
    obtain ⟨u, hu⟩ := Triangle.yoneda_exact₃ T hT g hg2
    by_cases hpd1 : p = d + 1
    · subst p
      let e1 : (T.obj₁⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧ ≅ T.obj₁ := (shiftFunctorCompIsoId 𝒞 1 (-1) (by omega)).app T.obj₁
      let e2 : (W⟦d + 1⟧)⟦(-1 : ℤ)⟧ ≅ W⟦d⟧ := (shiftFunctorAdd' 𝒞 (d + 1) (-1) d (by omega)).symm.app W
      let u' : T.obj₁ ⟶ W⟦d⟧ := e1.inv ≫ u⟦(-1 : ℤ)⟧' ≫ e2.hom
      obtain ⟨v, hv⟩ := hf_bij.2 u'
      let w : T.obj₂⟦(1 : ℤ)⟧ ⟶ W⟦d + 1⟧ :=
        (shiftFunctor 𝒞 (-1 : ℤ)).preimage
          ((shiftFunctorCompIsoId 𝒞 1 (-1) (by omega)).hom.app T.obj₂ ≫ v ≫ e2.inv)
      have hu_fac : u = T.mor₁⟦(1 : ℤ)⟧' ≫ w := by
        apply (shiftFunctor 𝒞 (-1 : ℤ)).map_injective
        rw [Functor.map_comp, (shiftFunctor 𝒞 (-1 : ℤ)).map_preimage]
        have hnat := ((shiftFunctorCompIsoId 𝒞 1 (-1) (by omega)).hom.naturality T.mor₁).symm
        dsimp at hnat
        rw [← Category.assoc _ ((shiftFunctorCompIsoId 𝒞 1 (-1) (by omega)).hom.app T.obj₂), ← hnat,
          Category.assoc]
        have hv' : T.mor₁ ≫ v = e1.inv ≫ u⟦(-1 : ℤ)⟧' ≫ e2.hom := hv
        rw [← Category.assoc T.mor₁ v e2.inv, hv']
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        change u⟦(-1 : ℤ)⟧' = e1.hom ≫ e1.inv ≫ u⟦(-1 : ℤ)⟧'
        rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      rw [hu, hu_fac, ← Category.assoc, comp_distTriang_mor_zero₃₁ T hT, zero_comp]
    · have hu0 : u = 0 := by
        have hSub := (extSingle_shift_left (s := 1) hA).2 p hpd1
        exact @Subsingleton.elim _ hSub u 0
      rw [hu, hu0, comp_zero]

/-- Compact triangularity property sufficient for preserving unique cones/fibers:
`F` sends every distinguished triangle `T` to a distinguished triangle `T'` whose vertices are
isomorphic to the respective images of the three vertices under `F` and whose `mor₁` matches `F.map T.mor₁` up to a nonzero scalar `c : k`
(holds for every `[F.IsTriangulated]` with `c = 1`, for every `shiftFunctor 𝒞 m` with `c = (-1)^m`,
and is closed under functor composition `F ⋙ G`!). -/
def PreservesDistTriangleMor1 (k : Type u) [Field k] {𝒞 : Type*} [Category 𝒞]
    [HasZeroObject 𝒞] [HasShift 𝒞 ℤ] [Preadditive 𝒞]
    [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞] [Linear k 𝒞]
    (F : 𝒞 ⥤ 𝒞) : Prop :=
  ∀ T : Triangle 𝒞, T ∈ distTriang 𝒞 →
    ∃ (c : k) (T' : Triangle 𝒞)
      (e1 : T'.obj₁ ≅ F.obj T.obj₁) (e2 : T'.obj₂ ≅ F.obj T.obj₂) (e3 : T'.obj₃ ≅ F.obj T.obj₃),
      c ≠ 0 ∧ T' ∈ distTriang 𝒞 ∧ e1.inv ≫ T'.mor₁ ≫ e2.hom = c • F.map T.mor₁

lemma preservesDistTriangleMor1_of_isTriangulated (F : 𝒞 ⥤ 𝒞) [F.CommShift ℤ] [F.IsTriangulated] :
    PreservesDistTriangleMor1 k F := fun T hT =>
  ⟨1, F.mapTriangle.obj T, Iso.refl _, Iso.refl _, Iso.refl _, one_ne_zero,
    F.map_distinguished T hT, by simp⟩

lemma preservesDistTriangleMor1_shift (m : ℤ) :
    PreservesDistTriangleMor1 k (shiftFunctor 𝒞 m) := fun T hT => by
  rcases Int.units_eq_one_or m.negOnePow with hm | hm
  · refine ⟨1, (Triangle.shiftFunctor 𝒞 m).obj T, Iso.refl _, Iso.refl _, Iso.refl _,
      one_ne_zero, Triangle.shift_distinguished T hT m, ?_⟩
    change 𝟙 _ ≫ (m.negOnePow • (shiftFunctor 𝒞 m).map T.mor₁) ≫ 𝟙 _ = (1 : k) • _
    rw [hm, one_smul, one_smul, Category.id_comp, Category.comp_id]
  · refine ⟨-1, (Triangle.shiftFunctor 𝒞 m).obj T, Iso.refl _, Iso.refl _, Iso.refl _,
      neg_ne_zero.mpr one_ne_zero, Triangle.shift_distinguished T hT m, ?_⟩
    change 𝟙 _ ≫ (m.negOnePow • (shiftFunctor 𝒞 m).map T.mor₁) ≫ 𝟙 _ = (-1 : k) • _
    rw [hm, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul, neg_one_smul,
      Category.id_comp, Category.comp_id]

lemma preservesDistTriangleMor1_comp {F G : 𝒞 ⥤ 𝒞} [G.Linear k]
    (hF : PreservesDistTriangleMor1 k F) (hG : PreservesDistTriangleMor1 k G) :
    PreservesDistTriangleMor1 k (F ⋙ G) := fun T hT => by
  obtain ⟨c₁, T₁, e1, e2, e3, hc₁, hT₁, hmor₁⟩ := hF T hT
  obtain ⟨c₂, T₂, f1, f2, f3, hc₂, hT₂, hmor₂⟩ := hG T₁ hT₁
  refine ⟨c₂ * c₁, T₂, f1 ≪≫ G.mapIso e1, f2 ≪≫ G.mapIso e2, f3 ≪≫ G.mapIso e3,
    mul_ne_zero hc₂ hc₁, hT₂, ?_⟩
  change (G.map e1.inv ≫ f1.inv) ≫ T₂.mor₁ ≫ (f2.hom ≫ G.map e2.hom) = (c₂ * c₁) • G.map (F.map T.mor₁)
  rw [Category.assoc, ← Category.assoc T₂.mor₁ f2.hom, ← Category.assoc f1.inv (T₂.mor₁ ≫ f2.hom), hmor₂]
  rw [Linear.smul_comp, Linear.comp_smul, ← G.map_comp, ← G.map_comp, hmor₁,
    G.map_smul, smul_smul]

/-- **Exact autoequivalence preserves unique cone of a 1-dim morphism:**
If `F : 𝒞 ⥤ 𝒞` is a `k`-linear faithful functor preserving distinguished triangles (up to nonzero
scalar on `mor₁`), `T : A →[α] B → C → A[1]` has `α ≠ 0` and `(A ⟶ B) ≃ₗ[k] k`, and
`F A ≅ A`, `F B ≅ B`, then `F C ≅ C`! -/
lemma equiv_preserves_unique_cone (F : 𝒞 ⥤ 𝒞) [F.Additive] [F.Linear k] [F.Faithful]
    (hTri : PreservesDistTriangleMor1 k F)
    {T : Triangle 𝒞} (hT : T ∈ distTriang 𝒞)
    (eAB : (T.obj₁ ⟶ T.obj₂) ≃ₗ[k] k) (hα : T.mor₁ ≠ 0)
    (e1 : F.obj T.obj₁ ≅ T.obj₁) (e2 : F.obj T.obj₂ ≅ T.obj₂) :
    Nonempty (F.obj T.obj₃ ≅ T.obj₃) := by
  obtain ⟨c0, T', f1, f2, f3, hc0, hT', hmor⟩ := hTri T hT
  let u1 : T'.obj₁ ≅ T.obj₁ := f1 ≪≫ e1
  let u2 : T'.obj₂ ≅ T.obj₂ := f2 ≪≫ e2
  let g : T.obj₁ ⟶ T.obj₂ := u1.inv ≫ T'.mor₁ ≫ u2.hom
  have hg_eq0 : g = c0 • (e1.inv ≫ F.map T.mor₁ ≫ e2.hom) := by
    change (e1.inv ≫ f1.inv) ≫ T'.mor₁ ≫ (f2.hom ≫ e2.hom) = _
    rw [Category.assoc, ← Category.assoc T'.mor₁ f2.hom, ← Category.assoc f1.inv (T'.mor₁ ≫ f2.hom),
      hmor, Linear.smul_comp, Linear.comp_smul]
  have hg_ne : g ≠ 0 := fun h0 => by
    have h0' : e1.inv ≫ F.map T.mor₁ ≫ e2.hom = 0 := by
      have h1 := congrArg (fun x => c0⁻¹ • x) (hg_eq0.symm.trans h0)
      simpa [smul_smul, inv_mul_cancel₀ hc0] using h1
    have h1 : F.map T.mor₁ = 0 :=
      (cancel_mono e2.hom).mp ((cancel_epi e1.inv).mp (by simpa [Category.assoc] using h0'))
    exact hα (F.map_injective (h1.trans (F.map_zero _ _).symm))
  have hα_val : eAB T.mor₁ ≠ 0 := fun h0 => hα (eAB.injective (h0.trans (map_zero eAB).symm))
  let c : k := eAB g * (eAB T.mor₁)⁻¹
  have hc_ne : c ≠ 0 := mul_ne_zero (fun h0 => hg_ne (eAB.injective (h0.trans (map_zero eAB).symm))) (inv_ne_zero hα_val)
  have hg_eq : g = c • T.mor₁ := by
    apply eAB.injective
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hα_val, mul_one]
  -- Rescale `u1` by `c`: `(c • u1.hom)` is still an iso with inverse `c⁻¹ • u1.inv`!
  let u1' : T'.obj₁ ≅ T.obj₁ :=
    { hom := c • u1.hom
      inv := c⁻¹ • u1.inv
      hom_inv_id := by rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hc_ne, one_smul, Iso.hom_inv_id]
      inv_hom_id := by rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hc_ne, one_smul, Iso.inv_hom_id] }
  have hComm : T'.mor₁ ≫ u2.hom = u1'.hom ≫ T.mor₁ := by
    change T'.mor₁ ≫ u2.hom = (c • u1.hom) ≫ T.mor₁
    rw [Linear.smul_comp, ← Linear.comp_smul, ← hg_eq]
    simp [g, ← Category.assoc]
  obtain ⟨u, hu₁, hu₂⟩ := complete_distinguished_triangle_morphism T' T hT' hT u1'.hom u2.hom hComm
  let φ : T' ⟶ T := ⟨u1'.hom, u2.hom, u, hComm, hu₁, hu₂⟩
  have hIsoU : IsIso φ.hom₃ := isIso₃_of_isIso₁₂ φ hT' hT u1'.isIso_hom u2.isIso_hom
  exact ⟨f3.symm ≪≫ @asIso _ _ _ _ u hIsoU⟩

/-- Exact dual: exact autoequivalence preserves unique fiber `R` in `R → P →[β] Q → R[1]`! -/
lemma equiv_preserves_unique_fib (F : 𝒞 ⥤ 𝒞) [F.Additive] [F.Linear k] [F.Faithful]
    (hTri : PreservesDistTriangleMor1 k F)
    (hShift : ∀ (X : 𝒞) (s : ℤ), F.obj (X⟦s⟧) ≅ (F.obj X)⟦s⟧)
    {T : Triangle 𝒞} (hT : T ∈ distTriang 𝒞)
    (ePQ : (T.obj₂ ⟶ T.obj₃) ≃ₗ[k] k) (hβ : T.mor₂ ≠ 0)
    (e2 : F.obj T.obj₂ ≅ T.obj₂) (e3 : F.obj T.obj₃ ≅ T.obj₃) :
    Nonempty (F.obj T.obj₁ ≅ T.obj₁) := by
  have hRot := rot_of_distTriang T hT
  rcases equiv_preserves_unique_cone (k := k) F hTri hRot ePQ hβ e2 e3 with ⟨eSh⟩
  have e1 : (F.obj T.obj₁)⟦(1 : ℤ)⟧ ≅ T.obj₁⟦(1 : ℤ)⟧ :=
    (hShift T.obj₁ 1).symm ≪≫ eSh
  exact ⟨(shiftFunctorCompIsoId 𝒞 1 (-1) (by omega)).symm.app (F.obj T.obj₁) ≪≫
    (shiftFunctor 𝒞 (-1 : ℤ)).mapIso e1 ≪≫ (shiftFunctorCompIsoId 𝒞 1 (-1) (by omega)).app T.obj₁⟩

lemma isExceptional_shift {X : 𝒞} (s : ℤ) (h : IsExceptional k X) :
    IsExceptional k (X⟦s⟧) :=
  isExceptional_of_extSingle0 (by
    have h1 := extSingle_shift_left (s := s) (extSingle_shift_right (s := s) (extSingle0_of_isExceptional h))
    simpa using h1)

lemma symm_one_ne_zero_hom {X Y : 𝒞} (e : (X ⟶ Y) ≃ₗ[k] k) : e.symm 1 ≠ 0 :=
  fun h0 => one_ne_zero (α := k) (by
    have hadd : e.symm 1 + e.symm 1 = e.symm 1 :=
      (congrArg (fun x => e.symm 1 + x) h0).trans (add_zero _)
    have h2 := congrArg e hadd
    rw [LinearEquiv.map_add, LinearEquiv.apply_symm_apply] at h2
    simpa using congrArg (fun x : k => x - 1) h2)

end ResidualE6Helpers

/-! ### Complete Proof of Theorem 5.6 & Headline Theorem 1.2(1)–(3) -/

section Theorem12Proof

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
variable (D : E6AdjointObjects k)
variable [HasZeroObject (BoundedCoherentDerived D.X.X)]
  [HasShift (BoundedCoherentDerived D.X.X) ℤ]
  [Preadditive (BoundedCoherentDerived D.X.X)]
  [∀ n : ℤ, (shiftFunctor (BoundedCoherentDerived D.X.X) n).Additive]
  [Pretriangulated (BoundedCoherentDerived D.X.X)]
  [Linear k (BoundedCoherentDerived D.X.X)]
variable [PreservesFiniteLimits (Scheme.Modules.pullback D.sigmaIso.hom)]
variable (hCore : CoreBundleCoherence D)
variable (T sigmaStar : BoundedCoherentDerived D.X.X ≌ BoundedCoherentDerived D.X.X)
variable [T.functor.Additive] [T.functor.CommShift ℤ] [T.functor.IsTriangulated]
variable [T.inverse.Additive] [T.inverse.CommShift ℤ] [T.inverse.IsTriangulated]
variable [T.functor.Linear k] [T.inverse.Linear k]
variable [sigmaStar.functor.Additive] [sigmaStar.functor.CommShift ℤ] [sigmaStar.functor.IsTriangulated]
variable [sigmaStar.inverse.Additive] [sigmaStar.inverse.CommShift ℤ] [sigmaStar.inverse.IsTriangulated]

/-- **Theorem 1.2 under the hypotheses of `PrintedInputsThm12`:**
Discharges `MainStatements.Theorem_1_2_Statement` verbatim:
- **(1)** `E = 𝒮^{3ω₁}(-1)` and `F = 𝒮^{3ω₆}(-1)` lie directly in `ℛ = 𝒩^⊥`, are mutually
  orthogonal, and `τ_ℛ^m(E) ≅ L_𝒩(𝒮^{3ω₁}(m-1))`, `τ_ℛ^m(F) ≅ L_𝒩(𝒮^{3ω₆}(m-1))` (`0 ≤ m ≤ 11`);
- **(2)** Natural isomorphisms of the given functors `τ_ℛ ≅ 𝕊_ℛ[1]`, `τ_ℛ⁶ ≅ σ_ℛ[11]`, `τ_ℛ¹² ≅ [22]`,
  `𝕊_ℛ⁶ ≅ σ_ℛ[5]`, `𝕊_ℛ¹² ≅ [10]`, and `τ_ℛ⁶(F) ≅ E[11]`, `τ_ℛ⁶(E) ≅ F[11]`;
- **(3)** Full 6-object exceptional collection `𝒞₆`, strong bipartite tilting collection
  `T_col = (T₁, …, T₆)` with `End_ℛ(⨁ T_col) ≃ₐ[k] PathAlgebra k E6Bipartite`, and exact
  `k`-linear triangulated equivalence `Φ : ℛ.FullSubcategory ≌ DbE6 k`! -/
private lemma end_biproduct_zero_congr
    {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear k 𝒞]
    {z2 : HasZeroMorphisms 𝒞}
    (T : Fin 6 → 𝒞)
    [h1 : @HasBiproduct _ _ _ Preadditive.preadditiveHasZeroMorphisms T]
    [h2 : @HasBiproduct _ _ _ z2 T]
    (h : Nonempty (End (@biproduct _ _ _ Preadditive.preadditiveHasZeroMorphisms T h1) ≃ₐ[k] PathAlgebra k E6Bipartite)) :
    Nonempty (End (@biproduct _ _ _ z2 T h2) ≃ₐ[k] PathAlgebra k E6Bipartite) := by
  cases Subsingleton.elim Preadditive.preadditiveHasZeroMorphisms z2
  cases Subsingleton.elim h1 h2
  exact h

set_option maxHeartbeats 1200000 in
theorem theorem_1_2
    (hN : RightAdmissibleData (rectLefschetzSpan D T (B0_res D hCore)))
    [HasZeroObject (R_res D hCore T).FullSubcategory]
    [HasShift (R_res D hCore T).FullSubcategory ℤ]
    [Preadditive (R_res D hCore T).FullSubcategory]
    [∀ n : ℤ, (shiftFunctor (R_res D hCore T).FullSubcategory n).Additive]
    [Pretriangulated (R_res D hCore T).FullSubcategory]
    [Linear k (R_res D hCore T).FullSubcategory]
    [∀ n : ℤ, (shiftFunctor (R_res D hCore T).FullSubcategory n).Linear k]
    [HasFiniteBiproducts (R_res D hCore T).FullSubcategory]
    [(R_res D hCore T).ι.Additive] [(R_res D hCore T).ι.CommShift ℤ]
    [(R_res D hCore T).ι.IsTriangulated] [(R_res D hCore T).ι.Linear k]
    (tauR sigmaR : (R_res D hCore T).FullSubcategory ≌ (R_res D hCore T).FullSubcategory)
    [tauR.functor.Additive] [tauR.functor.CommShift ℤ] [tauR.functor.IsTriangulated] [tauR.functor.Linear k]
    [tauR.inverse.Additive] [tauR.inverse.CommShift ℤ] [tauR.inverse.IsTriangulated] [tauR.inverse.Linear k]
    [sigmaR.functor.Additive] [sigmaR.functor.CommShift ℤ] [sigmaR.functor.IsTriangulated] [sigmaR.functor.Linear k]
    [sigmaR.inverse.Additive] [sigmaR.inverse.CommShift ℤ] [sigmaR.inverse.IsTriangulated] [sigmaR.inverse.Linear k]
    (serreR : SerreFunctorData k (R_res D hCore T).FullSubcategory)
    [serreR.equiv.functor.Additive] [serreR.equiv.functor.CommShift ℤ] [serreR.equiv.functor.IsTriangulated] [serreR.equiv.functor.Linear k]
    [serreR.equiv.inverse.Additive] [serreR.equiv.inverse.CommShift ℤ] [serreR.equiv.inverse.IsTriangulated] [serreR.equiv.inverse.Linear k]
    (hB0 : RightAdmissibleData (triangulatedSpan (fun Y => ∃ i : Fin 6, Y = B0_res D hCore i)))
    (P12 : PrintedInputsThm12 D hCore T sigmaStar (tauR := tauR) (sigmaR := sigmaR) (serreR := serreR)) :
    Theorem_1_2_Statement D hCore T sigmaStar (hN := hN) (tauR := tauR) (sigmaR := sigmaR) (serreR := serreR) (hB0 := hB0) := by
  intro hGeom hTauR hSigmaR
  let ℛ := R_res D hCore T
  let P := P12.P11
  -- Step 1: Discharge Theorem 1.2(1) via `theorem_1_2_part1`!
  obtain ⟨hE, hF, hEF, hFE, hPowers⟩ :=
    theorem_1_2_part1 D hCore T sigmaStar hN hB0 tauR P P12.octahedral_X hGeom hTauR
  refine ⟨hE, hF, ?_⟩
  let S3w1_obj := pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1
  let S3w6_obj := pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6
  let ER : ℛ.FullSubcategory := ⟨T.inverse.obj S3w1_obj, hE⟩
  let FR : ℛ.FullSubcategory := ⟨T.inverse.obj S3w6_obj, hF⟩
  let E1 := (functorPow tauR.functor 1).obj ER
  let E2 := (functorPow tauR.functor 2).obj ER
  let E3 := (functorPow tauR.functor 3).obj ER
  let F2 := (functorPow tauR.functor 2).obj FR
  let F3 := (functorPow tauR.functor 3).obj FR
  let F4 := (functorPow tauR.functor 4).obj FR
  let C6 : Fin 6 → ℛ.FullSubcategory := ![F2, F3, E1, F4, E2, E3]
  -- Step 2: Equation (5.4) (`C6` full exceptional) + Theorem 5.5 (periodicity & objectwise Serre)!
  have hC6_full : IsFullExceptionalCollection k C6 :=
    eq_5_4_C6_full_exceptional D hCore T sigmaStar hN hB0 tauR P P12.octahedral_X hGeom hTauR hE hF
  obtain ⟨hTau6F, hTau6E, hTau12E, hTau12F, hSerreE, hSerreF⟩ :=
    theorem_5_5_periodicity D hCore T sigmaStar hN hB0 tauR sigmaR serreR P12 hGeom hTauR hSigmaR hE hF
  -- Step 3: Compute all 15 forward `Ext` groups of `C6 = (F2, F3, E1, F4, E2, E3)`!
  -- Helper: `(τ^a X ⟶ (τ^b Y)⟦p⟧)` when `a ≥ b`: cancel `b`!
  have hCancelGe : ∀ (a b : ℕ) (X Y : ℛ.FullSubcategory) (p : ℤ),
      Nonempty (((functorPow tauR.functor (a + b)).obj X ⟶ ((functorPow tauR.functor b).obj Y)⟦p⟧) ≃ₗ[k]
        ((functorPow tauR.functor a).obj X ⟶ Y⟦p⟧)) := fun a b X Y p => by
    letI := functorPowEquiv_functor_additive tauR b
    letI := functorPowEquiv_functor_linear (k := k) tauR b
    letI := functorPowEquiv_functor_commShift tauR b
    have e1 := (extEquiv_of_equiv (k := k) (functorPowEquiv tauR b) ((functorPow tauR.functor a).obj X) Y p).symm
    have eL : (functorPow tauR.functor (a + b)).obj X ≅ (functorPowEquiv tauR b).functor.obj ((functorPow tauR.functor a).obj X) := by
      rw [functorPowEquiv_functor]; exact (functorPow_add_iso tauR.functor a b).app X
    have eR : (functorPow tauR.functor b).obj Y ≅ (functorPowEquiv tauR b).functor.obj Y :=
      eqToIso (by rw [functorPowEquiv_functor])
    exact ⟨(extEquiv_of_isos (k := k) eL eR p).trans e1⟩
  -- Helper: `(τ^a X ⟶ (τ^b Y)⟦p⟧)` when `b > a` (`r = 12 - (b - a)`): use `τ^{12} X ≅ X⟦22⟧`!
  -- `(τ^a X ⟶ (τ^b Y)⟦p⟧) ≃ (τ^{12+a} X ⟶ (τ^b Y)⟦p+22⟧) ≃ (τ^{12+a-b} X ⟶ Y⟦p+22⟧)`!
  have hCancelLt : ∀ (a b r : ℕ) (hr : r + b = 12 + a) (X Y : ℛ.FullSubcategory)
      (hX12 : (functorPow tauR.functor 12).obj X ≅ X⟦(22 : ℤ)⟧) (p : ℤ),
      Nonempty (((functorPow tauR.functor a).obj X ⟶ ((functorPow tauR.functor b).obj Y)⟦p⟧) ≃ₗ[k]
        ((functorPow tauR.functor r).obj X ⟶ Y⟦p + 22⟧)) := fun a b r hr X Y hX12 p => by
    letI := functorPow_commShift tauR.functor a
    have e12a : (functorPow tauR.functor (r + b)).obj X ≅ ((functorPow tauR.functor a).obj X)⟦(22 : ℤ)⟧ := by
      have eA : (functorPow tauR.functor (r + b)).obj X ≅ (functorPow tauR.functor (12 + a)).obj X :=
        eqToIso (by rw [hr])
      have eB := (functorPow_add_iso tauR.functor 12 a).app X
      have eC := (functorPow tauR.functor a).mapIso hX12
      have eD := ((functorPow tauR.functor a).commShiftIso 22).app X
      exact eA ≪≫ eB ≪≫ eC ≪≫ eD
    let eMap22 : ((functorPow tauR.functor a).obj X ⟶ ((functorPow tauR.functor b).obj Y)⟦p⟧) ≃ₗ[k]
        (((functorPow tauR.functor a).obj X)⟦(22 : ℤ)⟧ ⟶ (((functorPow tauR.functor b).obj Y)⟦p⟧)⟦(22 : ℤ)⟧) :=
      { toFun := (shiftFunctor ℛ.FullSubcategory (22 : ℤ)).map
        invFun := (shiftFunctor ℛ.FullSubcategory (22 : ℤ)).preimage
        left_inv := fun f => (shiftFunctor ℛ.FullSubcategory (22 : ℤ)).preimage_map f
        right_inv := fun g => (shiftFunctor ℛ.FullSubcategory (22 : ℤ)).map_preimage g
        map_add' := fun f g => (shiftFunctor ℛ.FullSubcategory (22 : ℤ)).map_add
        map_smul' := fun c f => (shiftFunctor ℛ.FullSubcategory (22 : ℤ)).map_smul c f }
    let eIso22 : (((functorPow tauR.functor a).obj X)⟦(22 : ℤ)⟧ ⟶ (((functorPow tauR.functor b).obj Y)⟦p⟧)⟦(22 : ℤ)⟧) ≃ₗ[k]
        (((functorPow tauR.functor a).obj X)⟦(22 : ℤ)⟧ ⟶ ((functorPow tauR.functor b).obj Y)⟦p + 22⟧) :=
      { toFun := fun g => g ≫ (shiftFunctorAdd' _ p 22 (p + 22) rfl).inv.app _
        invFun := fun h => h ≫ (shiftFunctorAdd' _ p 22 (p + 22) rfl).hom.app _
        left_inv := fun g => by simp [Category.assoc]
        right_inv := fun h => by simp [Category.assoc]
        map_add' := fun g₁ g₂ => Preadditive.add_comp _ _ _ _ _ _
        map_smul' := fun c g => Linear.smul_comp _ _ _ c g _ }
    have eSh := eMap22.trans eIso22
    have e2 := extEquiv_of_isos (k := k) e12a.symm (Iso.refl ((functorPow tauR.functor b).obj Y)) (p + 22)
    have e3 := (hCancelGe r b X Y (p + 22)).some
    exact ⟨(eSh.trans e2).trans e3⟩
  have hTab := fun m : Fin 12 => prop_5_3_ext_table D hCore T sigmaStar hN hB0 tauR P P12.octahedral_X hTauR hE hF m
  -- Exact 7 nonzero forward pairs of `C6`:
  have hF2_F3 : ExtSingle k F2 F3 (-1) :=
    ⟨⟨(hCancelLt 2 3 11 (by omega) FR FR hTau12F.some (-1)).some.trans (hTab 11).1.2.1.some⟩,
     fun p hp => (hCancelLt 2 3 11 (by omega) FR FR hTau12F.some p).some.toEquiv.subsingleton_congr.mpr ((hTab 11).1.2.2 (p + 22) (by omega))⟩
  have hF3_E1 : ExtSingle k F3 E1 4 :=
    ⟨⟨(hCancelGe 2 1 FR ER 4).some.trans (hTab 2).2.1.1.some⟩,
     fun p hp => (hCancelGe 2 1 FR ER p).some.toEquiv.subsingleton_congr.mpr ((hTab 2).2.1.2 p hp)⟩
  have hF3_F4 : ExtSingle k F3 F4 (-1) :=
    ⟨⟨(hCancelLt 3 4 11 (by omega) FR FR hTau12F.some (-1)).some.trans (hTab 11).1.2.1.some⟩,
     fun p hp => (hCancelLt 3 4 11 (by omega) FR FR hTau12F.some p).some.toEquiv.subsingleton_congr.mpr ((hTab 11).1.2.2 (p + 22) (by omega))⟩
  have hE1_F4 : ExtSingle k E1 F4 (-5) :=
    ⟨⟨(hCancelLt 1 4 9 (by omega) ER FR hTau12E.some (-5)).some.trans (hTab 9).2.2.1.some⟩,
     fun p hp => (hCancelLt 1 4 9 (by omega) ER FR hTau12E.some p).some.toEquiv.subsingleton_congr.mpr ((hTab 9).2.2.2 (p + 22) (by omega))⟩
  have hE1_E2 : ExtSingle k E1 E2 (-1) :=
    ⟨⟨(hCancelLt 1 2 11 (by omega) ER ER hTau12E.some (-1)).some.trans (hTab 11).1.1.1.some⟩,
     fun p hp => (hCancelLt 1 2 11 (by omega) ER ER hTau12E.some p).some.toEquiv.subsingleton_congr.mpr ((hTab 11).1.1.2 (p + 22) (by omega))⟩
  have hF4_E2 : ExtSingle k F4 E2 4 :=
    ⟨⟨(hCancelGe 2 2 FR ER 4).some.trans (hTab 2).2.1.1.some⟩,
     fun p hp => (hCancelGe 2 2 FR ER p).some.toEquiv.subsingleton_congr.mpr ((hTab 2).2.1.2 p hp)⟩
  have hE2_E3 : ExtSingle k E2 E3 (-1) :=
    ⟨⟨(hCancelLt 2 3 11 (by omega) ER ER hTau12E.some (-1)).some.trans (hTab 11).1.1.1.some⟩,
     fun p hp => (hCancelLt 2 3 11 (by omega) ER ER hTau12E.some p).some.toEquiv.subsingleton_congr.mpr ((hTab 11).1.1.2 (p + 22) (by omega))⟩
  -- Exact 8 vanishing forward pairs of `C6`:
  have hF2_E1 : ExtVanish F2 E1 := fun p => (hCancelGe 1 1 FR ER p).some.toEquiv.subsingleton_congr.mpr ((hTab 1).2.1 p)
  have hF2_F4 : ExtVanish F2 F4 := fun p => (hCancelLt 2 4 10 (by omega) FR FR hTau12F.some p).some.toEquiv.subsingleton_congr.mpr ((hTab 10).1.2 (p + 22))
  have hF2_E2 : ExtVanish F2 E2 := fun p => (hCancelGe 0 2 FR ER p).some.toEquiv.subsingleton_congr.mpr ((hTab 0).2.1 p)
  have hF2_E3 : ExtVanish F2 E3 := fun p => (hCancelLt 2 3 11 (by omega) FR ER hTau12F.some p).some.toEquiv.subsingleton_congr.mpr ((hTab 11).2.1 (p + 22))
  have hF3_E2 : ExtVanish F3 E2 := fun p => (hCancelGe 1 2 FR ER p).some.toEquiv.subsingleton_congr.mpr ((hTab 1).2.1 p)
  have hF3_E3 : ExtVanish F3 E3 := fun p => (hCancelGe 0 3 FR ER p).some.toEquiv.subsingleton_congr.mpr ((hTab 0).2.1 p)
  have hE1_E3 : ExtVanish E1 E3 := fun p => (hCancelLt 1 3 10 (by omega) ER ER hTau12E.some p).some.toEquiv.subsingleton_congr.mpr ((hTab 10).1.1 (p + 22))
  have hF4_E3 : ExtVanish F4 E3 := fun p => (hCancelGe 1 3 FR ER p).some.toEquiv.subsingleton_congr.mpr ((hTab 1).2.1 p)
  -- =================================================================================
  -- MUTATION 1: `E1⟦5⟧ →[α] F4 → M → E1⟦6⟧`
  -- =================================================================================
  have hE15_F4 : ExtSingle k (E1⟦(5 : ℤ)⟧) F4 0 := by
    have h := extSingle_shift_left (s := 5) hE1_F4; simpa using h
  have hE15_F4_hom := extSingle_hom0_equiv hE15_F4
  let α : E1⟦(5 : ℤ)⟧ ⟶ F4 := hE15_F4_hom.some.symm 1
  have hα_ne := symm_one_ne_zero_hom hE15_F4_hom.some
  have hZeroR : ∀ {U V : ℛ.FullSubcategory} {z1 z2 : HasZeroMorphisms ℛ.FullSubcategory},
      @OfNat.ofNat (U ⟶ V) 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ z1 U V)) =
      @OfNat.ofNat (U ⟶ V) 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ z2 U V)) := fun {U V z1 z2} => by
    cases Subsingleton.elim z1 z2; rfl
  have hF2_exc : IsExceptional k F2 := hC6_full.1.1 0
  have hF3_exc : IsExceptional k F3 := hC6_full.1.1 1
  have hE1_exc : IsExceptional k E1 := hC6_full.1.1 2
  have hF4_exc : IsExceptional k F4 := hC6_full.1.1 3
  have hE2_exc : IsExceptional k E2 := hC6_full.1.1 4
  have hE3_exc : IsExceptional k E3 := hC6_full.1.1 5
  have hDistM := distinguished_cocone_triangle α
  let triM : Triangle ℛ.FullSubcategory :=
    Triangle.mk α hDistM.choose_spec.choose hDistM.choose_spec.choose_spec.choose
  have hTriM : triM ∈ distTriang ℛ.FullSubcategory := hDistM.choose_spec.choose_spec.choose_spec
  set M := triM.obj₃
  -- (a) `Ext^•(F2, M) = 0`, `Ext^•(M, E3) = 0`, `Ext^•(M, F2) = 0`, `Ext^•(M, F3) = 0`, `Ext^•(E2, M) = 0`, `Ext^•(E3, M) = 0`
  have hF2_M : ExtVanish F2 M :=
    extVanish_third_right_of_distTriangle hTriM (extVanish_shift_right 5 hF2_E1) hF2_F4
  have hM_E3 : ExtVanish M E3 :=
    extVanish_third_left_of_distTriangle hTriM (extVanish_shift_left 5 hE1_E3) hF4_E3
  have hM_F2 : ExtVanish M F2 :=
    extVanish_third_left_of_distTriangle hTriM (extVanish_shift_left 5 (hC6_full.1.2 0 2 (by decide))) (hC6_full.1.2 0 3 (by decide))
  have hM_F3 : ExtVanish M F3 :=
    extVanish_third_left_of_distTriangle hTriM (extVanish_shift_left 5 (hC6_full.1.2 1 2 (by decide))) (hC6_full.1.2 1 3 (by decide))
  have hE2_M : ExtVanish E2 M :=
    extVanish_third_right_of_distTriangle hTriM (extVanish_shift_right 5 (hC6_full.1.2 2 4 (by decide))) (hC6_full.1.2 3 4 (by decide))
  have hE3_M : ExtVanish E3 M :=
    extVanish_third_right_of_distTriangle hTriM (extVanish_shift_right 5 (hC6_full.1.2 2 5 (by decide))) (hC6_full.1.2 3 5 (by decide))
  -- (b) `Ext^•(E1, M) = 0` (since `𝟙 E1 ≫ α⟦-5⟧' ≠ 0`)!
  have hE1_M : ExtVanish E1 M := by
    have hE1_E15 : ExtSingle k E1 (E1⟦(5 : ℤ)⟧) (-5) := by
      have h := extSingle_shift_right (s := 5) (extSingle0_of_isExceptional hE1_exc)
      simpa using h
    refine extVanish_cone_right_of_nonzero hTriM (-5) hE1_E15 hE1_F4 ?_
    refine ⟨(shiftFunctorCompIsoId _ 5 (-5) (by omega)).inv.app E1, fun h0 => hα_ne ?_⟩
    have h1 : α⟦(-5 : ℤ)⟧' = 0 :=
      (cancel_epi ((shiftFunctorCompIsoId _ 5 (-5) (by omega)).inv.app E1)).mp
        ((h0.trans hZeroR).trans comp_zero.symm)
    exact ((shiftFunctor _ (-5 : ℤ)).map_injective
      (h1.trans (Functor.map_zero _ _ _).symm)).trans hZeroR
  -- (c) `Ext^•(F3, M) = 0` via **Serre-duality Yoneda pairing 1**: `𝕊_ℛ(F3) ≅ F4[-1]`!
  have hF3_M : ExtVanish F3 M := by
    have hF3_E15 : ExtSingle k F3 (E1⟦(5 : ℤ)⟧) (-1) := by
      have h := extSingle_shift_right (s := 5) hF3_E1; simpa using h
    refine extVanish_cone_right_of_nonzero hTriM (-1) hF3_E15 hF3_F4 ?_
    let u0 : F3 ⟶ (E1⟦(5 : ℤ)⟧)⟦(-1 : ℤ)⟧ := hF3_E15.1.some.symm 1
    have hu0_ne := symm_one_ne_zero_hom hF3_E15.1.some
    have hv_ne : α⟦(-1 : ℤ)⟧' ≠
        @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ Preadditive.preadditiveHasZeroMorphisms _ _)) :=
      fun h0 => hα_ne (((shiftFunctor _ (-1 : ℤ)).map_injective
        ((h0.trans hZeroR).trans (Functor.map_zero _ _ _).symm)).trans hZeroR)
    let eV' : ((E1⟦(5 : ℤ)⟧)⟦(-1 : ℤ)⟧ ⟶ F4⟦(-1 : ℤ)⟧) ≃ₗ[k] k :=
      { toFun := fun g => hE15_F4_hom.some ((shiftFunctor ℛ.FullSubcategory (-1 : ℤ)).preimage g)
        invFun := fun r => (shiftFunctor ℛ.FullSubcategory (-1 : ℤ)).map (hE15_F4_hom.some.symm r)
        left_inv := fun g => by simp
        right_inv := fun r => by simp
        map_add' := fun g₁ g₂ => by
          have hpre : (shiftFunctor ℛ.FullSubcategory (-1 : ℤ)).preimage (g₁ + g₂) =
              (shiftFunctor ℛ.FullSubcategory (-1 : ℤ)).preimage g₁ +
              (shiftFunctor ℛ.FullSubcategory (-1 : ℤ)).preimage g₂ :=
            (shiftFunctor ℛ.FullSubcategory (-1 : ℤ)).map_injective (by
              rw [Functor.map_add, (shiftFunctor _ (-1 : ℤ)).map_preimage,
                (shiftFunctor _ (-1 : ℤ)).map_preimage, (shiftFunctor _ (-1 : ℤ)).map_preimage])
          rw [hpre, map_add]
        map_smul' := fun r g => by
          have hpre : (shiftFunctor ℛ.FullSubcategory (-1 : ℤ)).preimage (r • g) =
              r • (shiftFunctor ℛ.FullSubcategory (-1 : ℤ)).preimage g :=
            (shiftFunctor ℛ.FullSubcategory (-1 : ℤ)).map_injective (by
              rw [Functor.map_smul, (shiftFunctor _ (-1 : ℤ)).map_preimage,
                (shiftFunctor _ (-1 : ℤ)).map_preimage])
          rw [hpre, map_smul]; rfl }
    exact ⟨u0, serre_pairing_nonzero serreR (hSerreF 3).some hF3_E15.1.some eV' hu0_ne hv_ne⟩
  -- (d) `Ext^•(M, E2) = 0` via **Serre-duality Yoneda pairing 2**: `𝕊_ℛ(E1) ≅ E2[-1]`!
  have hM_E2 : ExtVanish M E2 := by
    have hE15_E2 : ExtSingle k (E1⟦(5 : ℤ)⟧) E2 4 := by
      have h := extSingle_shift_left (s := 5) hE1_E2; simpa using h
    refine extVanish_cone_left_of_nonzero hTriM 4 hE15_E2 hF4_E2 ?_
    let v0 : F4 ⟶ E2⟦(4 : ℤ)⟧ := hF4_E2.1.some.symm 1
    have hv0_ne := symm_one_ne_zero_hom hF4_E2.1.some
    -- Shift `α` and `v0` by `-5` so `α[-5] : E1 ⟶ F4[-5]` and `v0[-5] : F4[-5] ⟶ E2[-1] ≅ 𝕊_ℛ(E1)`!
    let isoE1 : E1 ≅ (E1⟦(5 : ℤ)⟧)⟦(-5 : ℤ)⟧ := (shiftFunctorCompIsoId _ 5 (-5) (by omega)).symm.app E1
    let isoE2 : (E2⟦(4 : ℤ)⟧)⟦(-5 : ℤ)⟧ ≅ E2⟦(-1 : ℤ)⟧ := (shiftFunctorAdd' _ 4 (-5) (-1) (by omega)).symm.app E2
    let u_s : E1 ⟶ F4⟦(-5 : ℤ)⟧ := isoE1.hom ≫ α⟦(-5 : ℤ)⟧'
    let v_s : F4⟦(-5 : ℤ)⟧ ⟶ E2⟦(-1 : ℤ)⟧ := v0⟦(-5 : ℤ)⟧' ≫ isoE2.hom
    have hu_s_ne : u_s ≠
        @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ Preadditive.preadditiveHasZeroMorphisms _ _)) :=
      fun h0 => hα_ne (((shiftFunctor _ (-5 : ℤ)).map_injective
        (((cancel_epi isoE1.hom).mp ((h0.trans hZeroR).trans comp_zero.symm)).trans
          (Functor.map_zero _ _ _).symm)).trans hZeroR)
    have hv_s_ne : v_s ≠
        @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ Preadditive.preadditiveHasZeroMorphisms _ _)) :=
      fun h0 => hv0_ne (((shiftFunctor _ (-5 : ℤ)).map_injective
        (((cancel_mono isoE2.hom).mp ((h0.trans hZeroR).trans zero_comp.symm)).trans
          (Functor.map_zero _ _ _).symm)).trans hZeroR)
    have hF4m5_E2m1 : Nonempty ((F4⟦(-5 : ℤ)⟧ ⟶ E2⟦(-1 : ℤ)⟧) ≃ₗ[k] k) := by
      have h := extSingle_shift_left (s := -5) hF4_E2
      exact h.1
    have huv_ne :=
      serre_pairing_nonzero serreR (hSerreE 1).some hE1_F4.1.some hF4m5_E2m1.some hu_s_ne hv_s_ne
    refine ⟨v0, fun h0 => huv_ne ?_⟩
    have h0' : α ≫ v0 = 0 := h0.trans hZeroR
    dsimp only [u_s, v_s]
    rw [Category.assoc, ← Category.assoc (α⟦(-5 : ℤ)⟧'), ← Functor.map_comp, h0',
      Functor.map_zero, zero_comp, comp_zero]
    exact hZeroR
  -- (e) `Ext^•(M, E1) = k[-6]` (`Ext^p(M, E1) ≃ Ext^p(E1⟦6⟧, E1)`) and `IsExceptional k M`!
  have hM_E1 : ExtSingle k M E1 6 := by
    have hF4_E1 : ExtVanish F4 E1 := hC6_full.1.2 2 3 (by decide)
    have hE16_E1 : ExtSingle k ((E1⟦(5 : ℤ)⟧)⟦(1 : ℤ)⟧) E1 6 := by
      have h := extSingle_shift_left (s := 1) (extSingle_shift_left (s := 5) (extSingle0_of_isExceptional hE1_exc))
      simpa using h
    exact ⟨⟨(extIsoLeft_of_mid_zero k hTriM hF4_E1 6).symm.trans hE16_E1.1.some⟩,
      fun p hp => (extIsoLeft_of_mid_zero k hTriM hF4_E1 p).symm.toEquiv.subsingleton_congr.mpr (hE16_E1.2 p hp)⟩
  have hM_exc : IsExceptional k M := by
    apply isExceptional_of_extSingle0
    have hF4_exc0 := extSingle0_of_isExceptional hF4_exc
    have hF4_M : ExtSingle k F4 M 0 :=
      ⟨⟨(extIsoRight_of_first_zero k hTriM (extVanish_shift_right 5 (hC6_full.1.2 2 3 (by decide))) 0).symm.trans hF4_exc0.1.some⟩,
       fun p hp => (extIsoRight_of_first_zero k hTriM (extVanish_shift_right 5 (hC6_full.1.2 2 3 (by decide))) p).symm.toEquiv.subsingleton_congr.mpr (hF4_exc0.2 p hp)⟩
    exact ⟨⟨(extIsoLeft_of_first_zero k hTriM (extVanish_shift_left 5 hE1_M) 0).trans hF4_M.1.some⟩,
      fun p hp => (extIsoLeft_of_first_zero k hTriM (extVanish_shift_left 5 hE1_M) p).toEquiv.subsingleton_congr.mpr (hF4_M.2 p hp)⟩
  -- =================================================================================
  -- SHIFT TO `(P1, P2, P3, P4, P5, P6)`:
  -- `P1 = F2[-3], P2 = F3[-4], P3 = M[-6], P4 = E1, P5 = E2[-1], P6 = E3[-2]`
  -- =================================================================================
  let P1 := F2⟦(-3 : ℤ)⟧
  let P2 := F3⟦(-4 : ℤ)⟧
  let P3 := M⟦(-6 : ℤ)⟧
  let P4 := E1
  let P5 := E2⟦(-1 : ℤ)⟧
  let P6 := E3⟦(-2 : ℤ)⟧
  have hP1_exc : IsExceptional k P1 := isExceptional_shift (-3) hF2_exc
  have hP2_exc : IsExceptional k P2 := isExceptional_shift (-4) hF3_exc
  have hP3_exc : IsExceptional k P3 := isExceptional_shift (-6) hM_exc
  have hP4_exc : IsExceptional k P4 := hE1_exc
  have hP5_exc : IsExceptional k P5 := isExceptional_shift (-1) hE2_exc
  have hP6_exc : IsExceptional k P6 := isExceptional_shift (-2) hE3_exc
  -- The 5 nonzero forward edges of `(P1..P6)` (ALL in degree `0`!):
  have hP1_P2 : ExtSingle k P1 P2 0 := by
    have h := extSingle_shift_left (s := -3) (extSingle_shift_right (s := -4) hF2_F3); simpa using h
  have hP2_P4 : ExtSingle k P2 P4 0 := by
    have h := extSingle_shift_left (s := -4) hF3_E1; simpa using h
  have hP3_P4 : ExtSingle k P3 P4 0 := by
    have h := extSingle_shift_left (s := -6) hM_E1; simpa using h
  have hP4_P5 : ExtSingle k P4 P5 0 := by
    have h := extSingle_shift_right (s := -1) hE1_E2; simpa using h
  have hP5_P6 : ExtSingle k P5 P6 0 := by
    have h := extSingle_shift_left (s := -1) (extSingle_shift_right (s := -2) hE2_E3); simpa using h
  -- All 10 vanishing forward pairs of `(P1..P6)`:
  have hP1_P3 : ExtVanish P1 P3 := extVanish_shift_left (-3) (extVanish_shift_right (-6) hF2_M)
  have hP1_P4 : ExtVanish P1 P4 := extVanish_shift_left (-3) hF2_E1
  have hP1_P5 : ExtVanish P1 P5 := extVanish_shift_left (-3) (extVanish_shift_right (-1) hF2_E2)
  have hP1_P6 : ExtVanish P1 P6 := extVanish_shift_left (-3) (extVanish_shift_right (-2) hF2_E3)
  have hP2_P3 : ExtVanish P2 P3 := extVanish_shift_left (-4) (extVanish_shift_right (-6) hF3_M)
  have hP2_P5 : ExtVanish P2 P5 := extVanish_shift_left (-4) (extVanish_shift_right (-1) hF3_E2)
  have hP2_P6 : ExtVanish P2 P6 := extVanish_shift_left (-4) (extVanish_shift_right (-2) hF3_E3)
  have hP3_P5 : ExtVanish P3 P5 := extVanish_shift_left (-6) (extVanish_shift_right (-1) hM_E2)
  have hP3_P6 : ExtVanish P3 P6 := extVanish_shift_left (-6) (extVanish_shift_right (-2) hM_E3)
  have hP4_P6 : ExtVanish P4 P6 := extVanish_shift_right (-2) hE1_E3
  -- All 15 backward pairs of `(P1..P6)` vanish:
  have hP2_P1 : ExtVanish P2 P1 := extVanish_shift_left (-4) (extVanish_shift_right (-3) (hC6_full.1.2 0 1 (by decide)))
  have hP3_P1 : ExtVanish P3 P1 := extVanish_shift_left (-6) (extVanish_shift_right (-3) hM_F2)
  have hP3_P2 : ExtVanish P3 P2 := extVanish_shift_left (-6) (extVanish_shift_right (-4) hM_F3)
  have hP4_P1 : ExtVanish P4 P1 := extVanish_shift_right (-3) (hC6_full.1.2 0 2 (by decide))
  have hP4_P2 : ExtVanish P4 P2 := extVanish_shift_right (-4) (hC6_full.1.2 1 2 (by decide))
  have hP4_P3 : ExtVanish P4 P3 := extVanish_shift_right (-6) hE1_M
  have hP5_P1 : ExtVanish P5 P1 := extVanish_shift_left (-1) (extVanish_shift_right (-3) (hC6_full.1.2 0 4 (by decide)))
  have hP5_P2 : ExtVanish P5 P2 := extVanish_shift_left (-1) (extVanish_shift_right (-4) (hC6_full.1.2 1 4 (by decide)))
  have hP5_P3 : ExtVanish P5 P3 := extVanish_shift_left (-1) (extVanish_shift_right (-6) hE2_M)
  have hP5_P4 : ExtVanish P5 P4 := extVanish_shift_left (-1) (hC6_full.1.2 2 4 (by decide))
  have hP6_P1 : ExtVanish P6 P1 := extVanish_shift_left (-2) (extVanish_shift_right (-3) (hC6_full.1.2 0 5 (by decide)))
  have hP6_P2 : ExtVanish P6 P2 := extVanish_shift_left (-2) (extVanish_shift_right (-4) (hC6_full.1.2 1 5 (by decide)))
  have hP6_P3 : ExtVanish P6 P3 := extVanish_shift_left (-2) (extVanish_shift_right (-6) hE3_M)
  have hP6_P4 : ExtVanish P6 P4 := extVanish_shift_left (-2) (hC6_full.1.2 2 5 (by decide))
  have hP6_P5 : ExtVanish P6 P5 := extVanish_shift_left (-2) (extVanish_shift_right (-1) (hC6_full.1.2 4 5 (by decide)))
  -- =================================================================================
  -- MUTATION 2: `P1 →[f12] P2 → Q2 → P1[1]`
  -- =================================================================================
  have hP1_P2_hom := extSingle_hom0_equiv hP1_P2
  let f12 : P1 ⟶ P2 := hP1_P2_hom.some.symm 1
  have hf12_ne := symm_one_ne_zero_hom hP1_P2_hom.some
  have hDistQ2 := distinguished_cocone_triangle f12
  let triQ2 : Triangle ℛ.FullSubcategory :=
    Triangle.mk f12 hDistQ2.choose_spec.choose hDistQ2.choose_spec.choose_spec.choose
  have hTriQ2 : triQ2 ∈ distTriang ℛ.FullSubcategory := hDistQ2.choose_spec.choose_spec.choose_spec
  set Q2 := triQ2.obj₃
  have hP1_Q2 : ExtVanish P1 Q2 :=
    extVanish_cone_right_of_nonzero hTriQ2 0 (extSingle0_of_isExceptional hP1_exc) hP1_P2
      ⟨(shiftFunctorZero _ ℤ).inv.app P1, fun h0 => hf12_ne (((shiftFunctor _ (0 : ℤ)).map_injective
        (((cancel_epi ((shiftFunctorZero _ ℤ).inv.app P1)).mp ((h0.trans hZeroR).trans comp_zero.symm)).trans
          (Functor.map_zero _ _ _).symm)).trans hZeroR)⟩
  have hQ2_P1 : ExtSingle k Q2 P1 1 := by
    have h1 := extSingle_shift_left (s := 1) (extSingle0_of_isExceptional hP1_exc)
    have h1' : ExtSingle k (P1⟦(1 : ℤ)⟧) P1 1 := by simpa using h1
    exact ⟨⟨(extIsoLeft_of_mid_zero k hTriQ2 hP2_P1 1).symm.trans h1'.1.some⟩,
      fun p hp => (extIsoLeft_of_mid_zero k hTriQ2 hP2_P1 p).symm.toEquiv.subsingleton_congr.mpr (h1'.2 p hp)⟩
  have hQ2_exc : IsExceptional k Q2 := by
    apply isExceptional_of_extSingle0
    have hP2_Q2 : ExtSingle k P2 Q2 0 :=
      ⟨⟨(extIsoRight_of_first_zero k hTriQ2 hP2_P1 0).symm.trans (extSingle0_of_isExceptional hP2_exc).1.some⟩,
       fun p hp => (extIsoRight_of_first_zero k hTriQ2 hP2_P1 p).symm.toEquiv.subsingleton_congr.mpr ((extSingle0_of_isExceptional hP2_exc).2 p hp)⟩
    exact ⟨⟨(extIsoLeft_of_first_zero k hTriQ2 hP1_Q2 0).trans hP2_Q2.1.some⟩,
      fun p hp => (extIsoLeft_of_first_zero k hTriQ2 hP1_Q2 p).toEquiv.subsingleton_congr.mpr (hP2_Q2.2 p hp)⟩
  have hQ2_P4 : ExtSingle k Q2 P4 0 :=
    ⟨⟨(extIsoLeft_of_first_zero k hTriQ2 hP1_P4 0).trans hP2_P4.1.some⟩,
     fun p hp => (extIsoLeft_of_first_zero k hTriQ2 hP1_P4 p).toEquiv.subsingleton_congr.mpr (hP2_P4.2 p hp)⟩
  have hQ2_P3 : ExtVanish Q2 P3 := extVanish_third_left_of_distTriangle hTriQ2 hP1_P3 hP2_P3
  have hQ2_P5 : ExtVanish Q2 P5 := extVanish_third_left_of_distTriangle hTriQ2 hP1_P5 hP2_P5
  have hQ2_P6 : ExtVanish Q2 P6 := extVanish_third_left_of_distTriangle hTriQ2 hP1_P6 hP2_P6
  have hP3_Q2 : ExtVanish P3 Q2 := extVanish_third_right_of_distTriangle hTriQ2 hP3_P1 hP3_P2
  have hP4_Q2 : ExtVanish P4 Q2 := extVanish_third_right_of_distTriangle hTriQ2 hP4_P1 hP4_P2
  have hP5_Q2 : ExtVanish P5 Q2 := extVanish_third_right_of_distTriangle hTriQ2 hP5_P1 hP5_P2
  have hP6_Q2 : ExtVanish P6 Q2 := extVanish_third_right_of_distTriangle hTriQ2 hP6_P1 hP6_P2
  -- =================================================================================
  -- MUTATION 3: `P5 →[f56] P6 → Q6 → P5[1]`
  -- =================================================================================
  have hP5_P6_hom := extSingle_hom0_equiv hP5_P6
  let f56 : P5 ⟶ P6 := hP5_P6_hom.some.symm 1
  have hf56_ne := symm_one_ne_zero_hom hP5_P6_hom.some
  have hDistQ6 := distinguished_cocone_triangle f56
  let triQ6 : Triangle ℛ.FullSubcategory :=
    Triangle.mk f56 hDistQ6.choose_spec.choose hDistQ6.choose_spec.choose_spec.choose
  have hTriQ6 : triQ6 ∈ distTriang ℛ.FullSubcategory := hDistQ6.choose_spec.choose_spec.choose_spec
  set Q6 := triQ6.obj₃
  have hP5_Q6 : ExtVanish P5 Q6 :=
    extVanish_cone_right_of_nonzero hTriQ6 0 (extSingle0_of_isExceptional hP5_exc) hP5_P6
      ⟨(shiftFunctorZero _ ℤ).inv.app P5, fun h0 => hf56_ne (((shiftFunctor _ (0 : ℤ)).map_injective
        (((cancel_epi ((shiftFunctorZero _ ℤ).inv.app P5)).mp ((h0.trans hZeroR).trans comp_zero.symm)).trans
          (Functor.map_zero _ _ _).symm)).trans hZeroR)⟩
  have hQ6_P5 : ExtSingle k Q6 P5 1 := by
    have h1 := extSingle_shift_left (s := 1) (extSingle0_of_isExceptional hP5_exc)
    have h1' : ExtSingle k (P5⟦(1 : ℤ)⟧) P5 1 := by simpa using h1
    exact ⟨⟨(extIsoLeft_of_mid_zero k hTriQ6 hP6_P5 1).symm.trans h1'.1.some⟩,
      fun p hp => (extIsoLeft_of_mid_zero k hTriQ6 hP6_P5 p).symm.toEquiv.subsingleton_congr.mpr (h1'.2 p hp)⟩
  have hQ6_exc : IsExceptional k Q6 := by
    apply isExceptional_of_extSingle0
    have hP6_Q6 : ExtSingle k P6 Q6 0 :=
      ⟨⟨(extIsoRight_of_first_zero k hTriQ6 hP6_P5 0).symm.trans (extSingle0_of_isExceptional hP6_exc).1.some⟩,
       fun p hp => (extIsoRight_of_first_zero k hTriQ6 hP6_P5 p).symm.toEquiv.subsingleton_congr.mpr ((extSingle0_of_isExceptional hP6_exc).2 p hp)⟩
    exact ⟨⟨(extIsoLeft_of_first_zero k hTriQ6 hP5_Q6 0).trans hP6_Q6.1.some⟩,
      fun p hp => (extIsoLeft_of_first_zero k hTriQ6 hP5_Q6 p).toEquiv.subsingleton_congr.mpr (hP6_Q6.2 p hp)⟩
  have hP4_Q6 : ExtSingle k P4 Q6 (-1) := by
    have hConn := fun p => extIsoShiftOfDistTriangleMidZero k hTriQ6 hP4_P6 p
    have h0eq : (-1 : ℤ) + 1 = 0 := by omega
    exact ⟨⟨(hConn (-1)).trans (by rw [h0eq]; exact hP4_P5.1.some)⟩,
      fun p hp => (hConn p).toEquiv.subsingleton_congr.mpr (hP4_P5.2 (p + 1) (by omega))⟩
  have hQ2_Q6 : ExtVanish Q2 Q6 := extVanish_third_right_of_distTriangle hTriQ6 hQ2_P5 hQ2_P6
  have hP1_Q6 : ExtVanish P1 Q6 := extVanish_third_right_of_distTriangle hTriQ6 hP1_P5 hP1_P6
  have hP3_Q6 : ExtVanish P3 Q6 := extVanish_third_right_of_distTriangle hTriQ6 hP3_P5 hP3_P6
  have hQ6_Q2 : ExtVanish Q6 Q2 := extVanish_third_left_of_distTriangle hTriQ6 hP5_Q2 hP6_Q2
  have hQ6_P1 : ExtVanish Q6 P1 := extVanish_third_left_of_distTriangle hTriQ6 hP5_P1 hP6_P1
  have hQ6_P3 : ExtVanish Q6 P3 := extVanish_third_left_of_distTriangle hTriQ6 hP5_P3 hP6_P3
  have hQ6_P4 : ExtVanish Q6 P4 := extVanish_third_left_of_distTriangle hTriQ6 hP5_P4 hP6_P4
  -- =================================================================================
  -- MUTATION 4: `R4 → P4 →[β] Q6[-1] → R4[1]`
  -- =================================================================================
  let β : P4 ⟶ Q6⟦(-1 : ℤ)⟧ := hP4_Q6.1.some.symm 1
  have hβ_ne := symm_one_ne_zero_hom hP4_Q6.1.some
  have hDistR4 := distinguished_cocone_triangle₁ β
  let triR4 : Triangle ℛ.FullSubcategory :=
    Triangle.mk hDistR4.choose_spec.choose β hDistR4.choose_spec.choose_spec.choose
  have hTriR4 : triR4 ∈ distTriang ℛ.FullSubcategory := hDistR4.choose_spec.choose_spec.choose_spec
  set R4 := triR4.obj₁
  -- Key non-vanishing composition `β ≫ γ[-1] ≠ 0` (directly from `extIsoShiftOfDistTriangleMidZero` on `triQ6`!)
  have hβ_γ_ne : β ≫ ((Triangle.shiftFunctor _ (-1 : ℤ)).obj triQ6).mor₃ ≠ 0 := by
    let hConn := extIsoShiftOfDistTriangleMidZero k hTriQ6 hP4_P6 (-1)
    have hne : hConn β ≠
        @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ Preadditive.preadditiveHasZeroMorphisms _ _)) := by
      intro h0
      have hadd : hConn β + hConn β = hConn β :=
        (congrArg (fun x => hConn β + x) h0).trans (add_zero _)
      have h2 := hConn.injective ((map_add hConn β β).trans hadd)
      have h3 : β + β - β = β - β := congrArg (fun x => x - β) h2
      rw [add_sub_cancel_left, sub_self] at h3
      have h3' : β = @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ Preadditive.preadditiveHasZeroMorphisms _ _)) := h3
      exact hβ_ne (h3'.trans hZeroR)
    intro h0
    apply hne
    have hEval : hConn β = β ≫ ((Triangle.shiftFunctor _ (-1 : ℤ)).obj triQ6).mor₃ ≫
        (shiftFunctorAdd _ (-1) 1).inv.app P5 := rfl
    rw [hEval, ← Category.assoc, h0, zero_comp]
    exact hZeroR
  -- (a) `Ext^•(R4, Q6) = 0` (via `triR4.rotate : P4 →[β] Q6[-1] → R4[1] → P4[1]`, `β^* : End(Q6[-1]) → Hom(P4, Q6[-1])` nonzero!)
  have hR4_Q6 : ExtVanish R4 Q6 := by
    have hRotR4 := rot_of_distTriang triR4 hTriR4
    have hQ6m1_Q6 : ExtSingle k (Q6⟦(-1 : ℤ)⟧) Q6 (-1) := by
      have h := extSingle_shift_left (s := -1) (extSingle0_of_isExceptional hQ6_exc); simpa using h
    have hV1 : ExtVanish (R4⟦(1 : ℤ)⟧) Q6 :=
      extVanish_cone_left_of_nonzero hRotR4 (-1) hP4_Q6 hQ6m1_Q6
        ⟨𝟙 (Q6⟦(-1 : ℤ)⟧), by
          dsimp only [Triangle.rotate, triR4, Triangle.mk]
          rw [Category.comp_id]; exact hβ_ne⟩
    exact extVanish_of_iso_left ((shiftFunctorCompIsoId _ 1 (-1) (by omega)).app R4) (extVanish_shift_left (-1) hV1)
  -- (b) `Ext^•(R4, P5) = 0` (via `triR4.rotate : P4 →[β] Q6[-1] → R4[1] → P4[1]` + `β ≫ γ[-1] ≠ 0`!)
  have hR4_P5 : ExtVanish R4 P5 := by
    have hRotR4 := rot_of_distTriang triR4 hTriR4
    have hQ6m1_P5 : ExtSingle k (Q6⟦(-1 : ℤ)⟧) P5 0 := by
      have h := extSingle_shift_left (s := -1) hQ6_P5; simpa using h
    have hV1 : ExtVanish (R4⟦(1 : ℤ)⟧) P5 :=
      extVanish_cone_left_of_nonzero hRotR4 0 hP4_P5 hQ6m1_P5
        ⟨((Triangle.shiftFunctor _ (-1 : ℤ)).obj triQ6).mor₃ ≫ (shiftFunctorAdd' _ (-1) 1 0 (by omega)).inv.app P5, fun h0 =>
          hβ_γ_ne ((cancel_mono ((shiftFunctorAdd' _ (-1) 1 0 (by omega)).inv.app P5)).mp
            (((by simpa [Triangle.rotate, triR4, Category.assoc] using (h0.trans hZeroR)) :
              (β ≫ ((Triangle.shiftFunctor _ (-1 : ℤ)).obj triQ6).mor₃) ≫ (shiftFunctorAdd' _ (-1) 1 0 (by omega)).inv.app P5 = 0).trans zero_comp.symm))⟩
    exact extVanish_of_iso_left ((shiftFunctorCompIsoId _ 1 (-1) (by omega)).app R4) (extVanish_shift_left (-1) hV1)
  -- (c) All other `Ext`s with `R4`:
  have hQ2_R4 : ExtSingle k Q2 R4 0 :=
    ⟨⟨(extIsoRight_of_third_zero k hTriR4 (extVanish_shift_right (-1) hQ2_Q6) 0).trans hQ2_P4.1.some⟩,
     fun p hp => (extIsoRight_of_third_zero k hTriR4 (extVanish_shift_right (-1) hQ2_Q6) p).toEquiv.subsingleton_congr.mpr (hQ2_P4.2 p hp)⟩
  have hP3_R4 : ExtSingle k P3 R4 0 :=
    ⟨⟨(extIsoRight_of_third_zero k hTriR4 (extVanish_shift_right (-1) hP3_Q6) 0).trans hP3_P4.1.some⟩,
     fun p hp => (extIsoRight_of_third_zero k hTriR4 (extVanish_shift_right (-1) hP3_Q6) p).toEquiv.subsingleton_congr.mpr (hP3_P4.2 p hp)⟩
  have hQ6_R4 : ExtSingle k Q6 R4 2 := by
    have hQ6_Q6m2 : ExtSingle k Q6 (Q6⟦(-1 : ℤ)⟧) 1 := by
      have h := extSingle_shift_right (s := -1) (extSingle0_of_isExceptional hQ6_exc); simpa using h
    have hInvR4 := inv_rot_of_distTriang triR4 hTriR4
    -- `Q6[-2] → R4 → P4 → Q6[-1]` with `Ext^•(Q6, P4) = 0` ⇒ `Ext^p(Q6, R4) ≃ Ext^p(Q6, Q6[-2]) = k[-2]`!
    have hQ6_Q6m2' : ExtSingle k Q6 ((Q6⟦(-1 : ℤ)⟧)⟦(-1 : ℤ)⟧) 2 := by
      have h := extSingle_shift_right (s := -1) hQ6_Q6m2; simpa using h
    exact ⟨⟨(extIsoRight_of_third_zero k hInvR4 hQ6_P4 2).symm.trans hQ6_Q6m2'.1.some⟩,
      fun p hp => (extIsoRight_of_third_zero k hInvR4 hQ6_P4 p).symm.toEquiv.subsingleton_congr.mpr (hQ6_Q6m2'.2 p hp)⟩
  have hR4_exc : IsExceptional k R4 := by
    apply isExceptional_of_extSingle0
    have hR4_P4 : ExtSingle k R4 P4 0 :=
      ⟨⟨(extIsoLeft_of_third_zero k hTriR4 (extVanish_shift_left (-1) hQ6_P4) 0).symm.trans (extSingle0_of_isExceptional hP4_exc).1.some⟩,
       fun p hp => (extIsoLeft_of_third_zero k hTriR4 (extVanish_shift_left (-1) hQ6_P4) p).symm.toEquiv.subsingleton_congr.mpr ((extSingle0_of_isExceptional hP4_exc).2 p hp)⟩
    exact ⟨⟨(extIsoRight_of_third_zero k hTriR4 (extVanish_shift_right (-1) hR4_Q6) 0).trans hR4_P4.1.some⟩,
      fun p hp => (extIsoRight_of_third_zero k hTriR4 (extVanish_shift_right (-1) hR4_Q6) p).toEquiv.subsingleton_congr.mpr (hR4_P4.2 p hp)⟩
  have hP1_R4 : ExtVanish P1 R4 := extVanish_first_right_of_distTriangle hTriR4 hP1_P4 (extVanish_shift_right (-1) hP1_Q6)
  have hP5_R4 : ExtVanish P5 R4 := extVanish_first_right_of_distTriangle hTriR4 hP5_P4 (extVanish_shift_right (-1) hP5_Q6)
  have hR4_Q2 : ExtVanish R4 Q2 := extVanish_first_left_of_distTriangle hTriR4 hP4_Q2 (extVanish_shift_left (-1) hQ6_Q2)
  have hR4_P1 : ExtVanish R4 P1 := extVanish_first_left_of_distTriangle hTriR4 hP4_P1 (extVanish_shift_left (-1) hQ6_P1)
  have hR4_P3 : ExtVanish R4 P3 := extVanish_first_left_of_distTriangle hTriR4 hP4_P3 (extVanish_shift_left (-1) hQ6_P3)
  -- =================================================================================
  -- FINAL SHIFT TO STRONG BIPARTITE TILTING COLLECTION `T_col = (T1, T2, T3, T4, T5, T6)`:
  -- `T1 = Q2, T2 = P1[1], T3 = P3, T4 = Q6[-2], T5 = R4, T6 = P5[-1]`
  -- =================================================================================
  let T1 := Q2
  let T2 := P1⟦(1 : ℤ)⟧
  let T3 := P3
  let T4 := Q6⟦(-2 : ℤ)⟧
  let T5 := R4
  let T6 := P5⟦(-1 : ℤ)⟧
  let T_col : Fin 6 → ℛ.FullSubcategory := ![T1, T2, T3, T4, T5, T6]
  have hT_exc_obj : ∀ i : Fin 6, IsExceptional k (T_col i) := by
    intro i; fin_cases i
    · exact hQ2_exc
    · exact isExceptional_shift 1 hP1_exc
    · exact hP3_exc
    · exact isExceptional_shift (-2) hQ6_exc
    · exact hR4_exc
    · exact isExceptional_shift (-1) hP5_exc
  -- The 5 degree-0 arrows of `E6Bipartite` (`0→1`, `0→4`, `2→4`, `3→4`, `3→5`)!
  have hT1_T2 : ExtSingle k T1 T2 0 := by have h := extSingle_shift_right (s := 1) hQ2_P1; simpa using h
  have hT1_T5 : ExtSingle k T1 T5 0 := hQ2_R4
  have hT3_T5 : ExtSingle k T3 T5 0 := hP3_R4
  have hT4_T5 : ExtSingle k T4 T5 0 := by have h := extSingle_shift_left (s := -2) hQ6_R4; simpa using h
  have hT4_T6 : ExtSingle k T4 T6 0 := by
    have h := extSingle_shift_left (s := -2) (extSingle_shift_right (s := -1) hQ6_P5); simpa using h
  -- All other 25 off-diagonal pairs `(i, j)` vanish in ALL degrees!
  have hT_off_zero : ∀ i j : Fin 6, i ≠ j →
      ¬ (i = 0 ∧ j = 1) → ¬ (i = 0 ∧ j = 4) → ¬ (i = 2 ∧ j = 4) →
      ¬ (i = 3 ∧ j = 4) → ¬ (i = 3 ∧ j = 5) → ExtVanish (T_col i) (T_col j) := by
    intro i j hij h01 h04 h24 h34 h35
    fin_cases i <;> fin_cases j <;> simp at hij h01 h04 h24 h34 h35
    · exact hQ2_P3
    · exact extVanish_shift_right (-2) hQ2_Q6
    · exact extVanish_shift_right (-1) hQ2_P5
    · exact extVanish_shift_left 1 hP1_Q2
    · exact extVanish_shift_left 1 hP1_P3
    · exact extVanish_shift_left 1 (extVanish_shift_right (-2) hP1_Q6)
    · exact extVanish_shift_left 1 hP1_R4
    · exact extVanish_shift_left 1 (extVanish_shift_right (-1) hP1_P5)
    · exact hP3_Q2
    · exact extVanish_shift_right 1 hP3_P1
    · exact extVanish_shift_right (-2) hP3_Q6
    · exact extVanish_shift_right (-1) hP3_P5
    · exact extVanish_shift_left (-2) hQ6_Q2
    · exact extVanish_shift_left (-2) (extVanish_shift_right 1 hQ6_P1)
    · exact extVanish_shift_left (-2) hQ6_P3
    · exact hR4_Q2
    · exact extVanish_shift_right 1 hR4_P1
    · exact hR4_P3
    · exact extVanish_shift_right (-2) hR4_Q6
    · exact extVanish_shift_right (-1) hR4_P5
    · exact extVanish_shift_left (-1) hP5_Q2
    · exact extVanish_shift_left (-1) (extVanish_shift_right 1 hP5_P1)
    · exact extVanish_shift_left (-1) hP5_P3
    · exact extVanish_shift_left (-1) (extVanish_shift_right (-2) hP5_Q6)
    · exact extVanish_shift_left (-1) hP5_R4
  -- `T_col` is a STRONG exceptional collection!
  have hT_exc : IsExceptionalCollection k T_col :=
    ⟨hT_exc_obj, fun i j hij => hT_off_zero j i (ne_of_gt hij)
      (by intro ⟨h1, h2⟩; subst h1 h2; exact absurd hij (by decide))
      (by intro ⟨h1, h2⟩; subst h1 h2; exact absurd hij (by decide))
      (by intro ⟨h1, h2⟩; subst h1 h2; exact absurd hij (by decide))
      (by intro ⟨h1, h2⟩; subst h1 h2; exact absurd hij (by decide))
      (by intro ⟨h1, h2⟩; subst h1 h2; exact absurd hij (by decide))⟩
  have hT_strong : IsStrongExceptionalCollection k T_col := by
    refine ⟨hT_exc, fun i j n hn => ?_⟩
    by_cases hij : i = j
    · subst hij; exact (hT_exc_obj i).2 n hn
    · by_cases h01 : i = 0 ∧ j = 1
      · rcases h01 with ⟨rfl, rfl⟩; exact hT1_T2.2 n hn
      · by_cases h04 : i = 0 ∧ j = 4
        · rcases h04 with ⟨rfl, rfl⟩; exact hT1_T5.2 n hn
        · by_cases h24 : i = 2 ∧ j = 4
          · rcases h24 with ⟨rfl, rfl⟩; exact hT3_T5.2 n hn
          · by_cases h34 : i = 3 ∧ j = 4
            · rcases h34 with ⟨rfl, rfl⟩; exact hT4_T5.2 n hn
            · by_cases h35 : i = 3 ∧ j = 5
              · rcases h35 with ⟨rfl, rfl⟩; exact hT4_T6.2 n hn
              · exact hT_off_zero i j hij h01 h04 h24 h34 h35 n
  -- `T_col` is FULL in `ℛ` (reconstruct `C6 = (F2, F3, E1, F4, E2, E3)` back through the 4 triangles)!
  have hT_full : IsFullExceptionalCollection k T_col := by
    refine ⟨hT_exc, fun X => ?_⟩
    set S := triangulatedSpan (fun Y => ∃ i : Fin 6, Y = T_col i)
    have hQ2_in : S Q2 := le_triangulatedSpan _ _ ⟨0, rfl⟩
    have hP1_in : S P1 := S.prop_of_iso ((shiftFunctorCompIsoId _ 1 (-1) (by omega)).app P1)
      (S.le_shift (-1) _ (le_triangulatedSpan _ _ ⟨1, rfl⟩))
    have hP3_in : S P3 := le_triangulatedSpan _ _ ⟨2, rfl⟩
    have hQ6_in : S Q6 := S.prop_of_iso ((shiftFunctorCompIsoId _ (-2) 2 (by omega)).app Q6)
      (S.le_shift 2 _ (le_triangulatedSpan _ _ ⟨3, rfl⟩))
    have hR4_in : S R4 := le_triangulatedSpan _ _ ⟨4, rfl⟩
    have hP5_in : S P5 := S.prop_of_iso ((shiftFunctorCompIsoId _ (-1) 1 (by omega)).app P5)
      (S.le_shift 1 _ (le_triangulatedSpan _ _ ⟨5, rfl⟩))
    have hP4_in : S P4 := prop_of_distTriang triR4 hTriR4 hR4_in (S.le_shift (-1) _ hQ6_in)
    have hP6_in : S P6 := prop_of_distTriang triQ6 hTriQ6 hP5_in hQ6_in
    have hP2_in : S P2 := prop_of_distTriang triQ2 hTriQ2 hP1_in hQ2_in
    have hF2_in : S F2 := S.prop_of_iso ((shiftFunctorCompIsoId _ (-3) 3 (by omega)).app F2) (S.le_shift 3 _ hP1_in)
    have hF3_in : S F3 := S.prop_of_iso ((shiftFunctorCompIsoId _ (-4) 4 (by omega)).app F3) (S.le_shift 4 _ hP2_in)
    have hM_in : S M := S.prop_of_iso ((shiftFunctorCompIsoId _ (-6) 6 (by omega)).app M) (S.le_shift 6 _ hP3_in)
    have hE1_in : S E1 := hP4_in
    have hE2_in : S E2 := S.prop_of_iso ((shiftFunctorCompIsoId _ (-1) 1 (by omega)).app E2) (S.le_shift 1 _ hP5_in)
    have hE3_in : S E3 := S.prop_of_iso ((shiftFunctorCompIsoId _ (-2) 2 (by omega)).app E3) (S.le_shift 2 _ hP6_in)
    have hF4_in : S F4 := prop_of_distTriang triM hTriM (S.le_shift 5 _ hE1_in) hM_in
    have hSub : (fun Y => ∃ i : Fin 6, Y = C6 i) ≤ S := by
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> assumption
    exact ((triangulatedSpan_le_iff (T := S)).mpr hSub) X (hC6_full.2 X)
  -- PROVED `End (⨁ T_col) ≃ₐ[k] PathAlgebra k E6Bipartite` via `end_biproduct_iso_pathAlgebra_E6`!
  have hEndIso : Nonempty (End (⨁ T_col) ≃ₐ[k] PathAlgebra k E6Bipartite) :=
    end_biproduct_zero_congr T_col (end_biproduct_iso_pathAlgebra_E6 T_col
      (fun i => (hT_exc_obj i).1)
      (extSingle_hom0_equiv hT1_T2)
      (extSingle_hom0_equiv hT1_T5)
      (extSingle_hom0_equiv hT3_T5)
      (extSingle_hom0_equiv hT4_T5)
      (extSingle_hom0_equiv hT4_T6)
      (fun i j hij h01 h04 h24 h34 h35 => by
        refine subsingleton_of_forall_eq 0 fun f => ?_
        have h0 : f ≫ (shiftFunctorZero _ ℤ).inv.app (T_col j) = 0 :=
          @Subsingleton.elim _ (hT_off_zero i j hij h01 h04 h24 h34 h35 0) _ 0
        exact (cancel_mono ((shiftFunctorZero _ ℤ).inv.app (T_col j))).mp (by simpa using h0)))
  -- Exact `k`-linear triangulated equivalence `ℛ ≃ DbE6 k` via `[Bon89, Thm 6.2]` / `[Kel94]`!
  have hEquivDbE6 := P12.bondal_keller_tilting_E6 T_col hT_full hT_strong hEndIso
  -- =================================================================================
  -- STEP 4: FUNCTOR ISOMORPHISMS ON `ℛ` VIA `e6PathAlgebra_aut_inner` + `[RZ03]`/`[Yek99]`!
  -- =================================================================================
  -- Master helper: any exact `k`-linear dg-enhanced autoequivalence `G` fixing `F2, F3, E1, F4, E2, E3`
  -- fixes ALL 6 tilting summands `T_col 0..5` up to iso, hence `G ≅ 𝟭 ℛ`!
  have hTrivOfFixC6 : ∀ (G : ℛ.FullSubcategory ⥤ ℛ.FullSubcategory)
      [G.Additive] [G.Linear k] [G.Faithful],
      PreservesDistTriangleMor1 k G →
      (∀ (X : ℛ.FullSubcategory) (s : ℤ), G.obj (X⟦s⟧) ≅ (G.obj X)⟦s⟧) →
      IsDGEnhancedAutoequiv D tauR sigmaR serreR G →
      (∀ i : Fin 6, Nonempty (G.obj (C6 i) ≅ C6 i)) →
      Nonempty (G ≅ 𝟭 ℛ.FullSubcategory) := by
    intro G _ _ _ hTriG hShiftG hDG hFixC6
    rcases hFixC6 0 with ⟨eF2⟩
    rcases hFixC6 1 with ⟨eF3⟩
    rcases hFixC6 2 with ⟨eE1⟩
    rcases hFixC6 3 with ⟨eF4⟩
    rcases hFixC6 4 with ⟨eE2⟩
    rcases hFixC6 5 with ⟨eE3⟩
    let hFixSh : ∀ {X : ℛ.FullSubcategory} (s : ℤ), (G.obj X ≅ X) → (G.obj (X⟦s⟧) ≅ X⟦s⟧) :=
      fun {X} s e => hShiftG X s ≪≫ (shiftFunctor _ s).mapIso e
    rcases equiv_preserves_unique_cone (k := k) G hTriG hTriM hE15_F4_hom.some hα_ne (hFixSh 5 eE1) eF4 with ⟨eM⟩
    let eP1 := hFixSh (-3) eF2
    let eP2 := hFixSh (-4) eF3
    let eP3 := hFixSh (-6) eM
    let eP4 := eE1
    let eP5 := hFixSh (-1) eE2
    let eP6 := hFixSh (-2) eE3
    rcases equiv_preserves_unique_cone (k := k) G hTriG hTriQ2 hP1_P2_hom.some hf12_ne eP1 eP2 with ⟨eQ2⟩
    rcases equiv_preserves_unique_cone (k := k) G hTriG hTriQ6 hP5_P6_hom.some hf56_ne eP5 eP6 with ⟨eQ6⟩
    rcases equiv_preserves_unique_fib (k := k) G hTriG hShiftG hTriR4 hP4_Q6.1.some hβ_ne eP4 (hFixSh (-1) eQ6) with ⟨eR4⟩
    have hFixT : ∀ i : Fin 6, Nonempty (G.obj (T_col i) ≅ T_col i) := by
      intro i; fin_cases i
      · exact ⟨eQ2⟩
      · exact ⟨hFixSh 1 eP1⟩
      · exact ⟨eP3⟩
      · exact ⟨hFixSh (-2) eQ6⟩
      · exact ⟨eR4⟩
      · exact ⟨hFixSh (-1) eP5⟩
    obtain ⟨ψ, hψFix, hψTriv⟩ := P12.dg_autoequiv_inner_rigidity T_col hT_full hT_strong hEndIso G hDG hFixT
    exact hψTriv (e6PathAlgebra_aut_inner ψ hψFix)
  -- (A) `Ψ := tauR.functor ⋙ serreR.equiv.inverse ⋙ [-1] ≅ 𝟭 ℛ` ⇒ `tauR.functor ≅ serreR.equiv.functor ⋙ [1]`!
  let Ψ : ℛ.FullSubcategory ⥤ ℛ.FullSubcategory :=
    tauR.functor ⋙ serreR.equiv.inverse ⋙ shiftFunctor ℛ.FullSubcategory (-1 : ℤ)
  have hΨ_DG : IsDGEnhancedAutoequiv D tauR sigmaR serreR Ψ :=
    .comp .tau (.comp .serreInv (.shift (-1)))
  have hΨ_tri : PreservesDistTriangleMor1 k Ψ :=
    preservesDistTriangleMor1_comp (preservesDistTriangleMor1_of_isTriangulated tauR.functor)
      (preservesDistTriangleMor1_comp (preservesDistTriangleMor1_of_isTriangulated serreR.equiv.inverse)
        (preservesDistTriangleMor1_shift (-1)))
  have hΨ_shift : ∀ (X : ℛ.FullSubcategory) (s : ℤ), Ψ.obj (X⟦s⟧) ≅ (Ψ.obj X)⟦s⟧ := fun X s =>
    (shiftFunctor _ (-1 : ℤ)).mapIso
      (serreR.equiv.inverse.mapIso ((tauR.functor.commShiftIso s).app X) ≪≫
        (serreR.equiv.inverse.commShiftIso s).app (tauR.functor.obj X)) ≪≫
      (shiftFunctorComm ℛ.FullSubcategory s (-1)).app (serreR.equiv.inverse.obj (tauR.functor.obj X))
  have hΨ_fix : ∀ i : Fin 6, Nonempty (Ψ.obj (C6 i) ≅ C6 i) := by
    have hFixStep : ∀ (X : ℛ.FullSubcategory) (m : ℕ)
        (hSX : serreR.equiv.functor.obj ((functorPow tauR.functor m).obj X) ≅
          ((functorPow tauR.functor (m + 1)).obj X)⟦(-1 : ℤ)⟧),
        Nonempty (Ψ.obj ((functorPow tauR.functor m).obj X) ≅ (functorPow tauR.functor m).obj X) := by
      intro X m hSX
      have e1 : serreR.equiv.inverse.obj (((functorPow tauR.functor (m + 1)).obj X)⟦(-1 : ℤ)⟧) ≅
          (functorPow tauR.functor m).obj X :=
        serreR.equiv.inverse.mapIso hSX.symm ≪≫ serreR.equiv.unitIso.symm.app _
      exact ⟨((serreR.equiv.inverse.commShiftIso (-1 : ℤ)).app _).symm ≪≫ e1⟩
    intro i; fin_cases i
    · exact hFixStep FR 2 (hSerreF 2).some
    · exact hFixStep FR 3 (hSerreF 3).some
    · exact hFixStep ER 1 (hSerreE 1).some
    · exact hFixStep FR 4 (hSerreF 4).some
    · exact hFixStep ER 2 (hSerreE 2).some
    · exact hFixStep ER 3 (hSerreE 3).some
  rcases hTrivOfFixC6 Ψ hΨ_tri hΨ_shift hΨ_DG hΨ_fix with ⟨eΨ⟩
  have hTau_iso_Serre1 : Nonempty (tauR.functor ≅ serreR.equiv.functor ⋙ shiftFunctor ℛ.FullSubcategory (1 : ℤ)) := by
    -- From `tauR ⋙ serreR⁻¹ ⋙ [-1] ≅ 𝟭`, compose on the right with `[1] ⋙ serreR`!
    have e1 : tauR.functor ⋙ serreR.equiv.inverse ≅ shiftFunctor ℛ.FullSubcategory (1 : ℤ) :=
      (Functor.rightUnitor _).symm ≪≫
        whiskerLeftIso (tauR.functor ⋙ serreR.equiv.inverse) (shiftFunctorCompIsoId _ (-1) 1 (by omega)).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        whiskerRightIso ((Functor.associator _ _ _) ≪≫ eΨ) (shiftFunctor _ (1 : ℤ)) ≪≫
        Functor.leftUnitor _
    have e2 : tauR.functor ≅ shiftFunctor ℛ.FullSubcategory (1 : ℤ) ⋙ serreR.equiv.functor :=
      (Functor.rightUnitor _).symm ≪≫
        whiskerLeftIso tauR.functor serreR.equiv.counitIso.symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        whiskerRightIso e1 serreR.equiv.functor
    exact ⟨e2 ≪≫ serreR.equiv.functor.commShiftIso (1 : ℤ)⟩
  rcases hTau_iso_Serre1 with ⟨eTauS1⟩
  -- (B) `Ξ := sigmaR.functor ⋙ sigmaR.functor ≅ 𝟭 ℛ`!
  let Ξ : ℛ.FullSubcategory ⥤ ℛ.FullSubcategory := sigmaR.functor ⋙ sigmaR.functor
  have hΞ_DG : IsDGEnhancedAutoequiv D tauR sigmaR serreR Ξ := .comp .sigma .sigma
  have hΞ_fix : ∀ i : Fin 6, Nonempty (Ξ.obj (C6 i) ≅ C6 i) := by
    rcases sigmaR_swap_ER_FR D hCore T sigmaStar sigmaR P hGeom hSigmaR hE hF with ⟨⟨eSE⟩, ⟨eSF⟩⟩
    have hSig2_obj : ∀ (X : ℛ.FullSubcategory) (hS2X : sigmaR.functor.obj (sigmaR.functor.obj X) ≅ X) (m : ℕ),
        Nonempty (Ξ.obj ((functorPow tauR.functor m).obj X) ≅ (functorPow tauR.functor m).obj X) := by
      intro X hS2X m
      rcases sigmaR_comm_tauR_pow_obj D hCore T sigmaStar hB0 tauR sigmaR P hGeom hTauR hSigmaR m X with ⟨eC1⟩
      rcases sigmaR_comm_tauR_pow_obj D hCore T sigmaStar hB0 tauR sigmaR P hGeom hTauR hSigmaR m (sigmaR.functor.obj X) with ⟨eC2⟩
      exact ⟨sigmaR.functor.mapIso eC1 ≪≫ eC2 ≪≫ (functorPow tauR.functor m).mapIso hS2X⟩
    have eS2E : sigmaR.functor.obj (sigmaR.functor.obj ER) ≅ ER := sigmaR.functor.mapIso eSE ≪≫ eSF
    have eS2F : sigmaR.functor.obj (sigmaR.functor.obj FR) ≅ FR := sigmaR.functor.mapIso eSF ≪≫ eSE
    intro i; fin_cases i
    · exact hSig2_obj FR eS2F 2
    · exact hSig2_obj FR eS2F 3
    · exact hSig2_obj ER eS2E 1
    · exact hSig2_obj FR eS2F 4
    · exact hSig2_obj ER eS2E 2
    · exact hSig2_obj ER eS2E 3
  rcases hTrivOfFixC6 Ξ (preservesDistTriangleMor1_of_isTriangulated Ξ)
      (fun X s => (Ξ.commShiftIso s).app X) hΞ_DG hΞ_fix with ⟨eSig2⟩
  -- (C) `Φ_aut := functorPow tauR.functor 6 ⋙ [-11] ⋙ sigmaR.functor ≅ 𝟭 ℛ` ⇒ `τ_ℛ⁶ ≅ σ_ℛ[11]`!
  letI := functorPow_additive tauR.functor 6
  letI := functorPow_linear (k := k) tauR.functor 6
  letI := functorPow_commShift tauR.functor 6
  letI : (functorPow tauR.functor 6).IsTriangulated := by
    letI := functorPow_additive tauR.functor 1
    letI := functorPow_commShift tauR.functor 1
    letI := functorPow_additive tauR.functor 2
    letI := functorPow_commShift tauR.functor 2
    letI := functorPow_additive tauR.functor 3
    letI := functorPow_commShift tauR.functor 3
    letI := functorPow_additive tauR.functor 4
    letI := functorPow_commShift tauR.functor 4
    letI := functorPow_additive tauR.functor 5
    letI := functorPow_commShift tauR.functor 5
    change (((((((𝟭 ℛ.FullSubcategory) ⋙ tauR.functor) ⋙ tauR.functor) ⋙ tauR.functor) ⋙ tauR.functor) ⋙ tauR.functor) ⋙ tauR.functor).IsTriangulated
    infer_instance
  have hPow6_DG : IsDGEnhancedAutoequiv D tauR sigmaR serreR (functorPow tauR.functor 6) :=
    .comp (.comp (.comp (.comp (.comp (.comp .id .tau) .tau) .tau) .tau) .tau) .tau
  have hPow6_faithful : (functorPow tauR.functor 6).Faithful := by
    rw [← functorPowEquiv_functor tauR 6]; infer_instance
  let Φ_aut : ℛ.FullSubcategory ⥤ ℛ.FullSubcategory :=
    functorPow tauR.functor 6 ⋙ shiftFunctor ℛ.FullSubcategory (-11 : ℤ) ⋙ sigmaR.functor
  have hΦ_DG : IsDGEnhancedAutoequiv D tauR sigmaR serreR Φ_aut :=
    .comp hPow6_DG (.comp (.shift (-11)) .sigma)
  have hΦ_tri : PreservesDistTriangleMor1 k Φ_aut :=
    preservesDistTriangleMor1_comp (preservesDistTriangleMor1_of_isTriangulated (functorPow tauR.functor 6))
      (preservesDistTriangleMor1_comp (preservesDistTriangleMor1_shift (-11))
        (preservesDistTriangleMor1_of_isTriangulated sigmaR.functor))
  have hΦ_shift : ∀ (X : ℛ.FullSubcategory) (s : ℤ), Φ_aut.obj (X⟦s⟧) ≅ (Φ_aut.obj X)⟦s⟧ := fun X s =>
    sigmaR.functor.mapIso
      ((shiftFunctor _ (-11 : ℤ)).mapIso (((functorPow tauR.functor 6).commShiftIso s).app X) ≪≫
        (shiftFunctorComm ℛ.FullSubcategory s (-11)).app ((functorPow tauR.functor 6).obj X)) ≪≫
      (sigmaR.functor.commShiftIso s).app (((functorPow tauR.functor 6).obj X)⟦(-11 : ℤ)⟧)
  have hΦ_fix : ∀ i : Fin 6, Nonempty (Φ_aut.obj (C6 i) ≅ C6 i) := by
    rcases sigmaR_swap_ER_FR D hCore T sigmaStar sigmaR P hGeom hSigmaR hE hF with ⟨⟨eSE⟩, ⟨eSF⟩⟩
    have hFix6 : ∀ (X Y : ℛ.FullSubcategory)
        (h6XY : (functorPow tauR.functor 6).obj X ≅ Y⟦(11 : ℤ)⟧)
        (hSigY : sigmaR.functor.obj Y ≅ X) (m : ℕ),
        Nonempty (Φ_aut.obj ((functorPow tauR.functor m).obj X) ≅ (functorPow tauR.functor m).obj X) := by
      intro X Y h6XY hSigY m
      letI := functorPow_commShift tauR.functor m
      have eComm : (functorPow tauR.functor 6).obj ((functorPow tauR.functor m).obj X) ≅
          (functorPow tauR.functor m).obj ((functorPow tauR.functor 6).obj X) :=
        ((functorPow_add_iso tauR.functor m 6).app X).symm ≪≫
          eqToIso (by congr 2; omega) ≪≫
          (functorPow_add_iso tauR.functor 6 m).app X
      have e1 : ((functorPow tauR.functor 6).obj ((functorPow tauR.functor m).obj X))⟦(-11 : ℤ)⟧ ≅
          (functorPow tauR.functor m).obj Y :=
        (shiftFunctor _ (-11 : ℤ)).mapIso (eComm ≪≫ (functorPow tauR.functor m).mapIso h6XY ≪≫
          ((functorPow tauR.functor m).commShiftIso 11).app Y) ≪≫
          (shiftFunctorCompIsoId _ 11 (-11) (by omega)).app ((functorPow tauR.functor m).obj Y)
      rcases sigmaR_comm_tauR_pow_obj D hCore T sigmaStar hB0 tauR sigmaR P hGeom hTauR hSigmaR m Y with ⟨eSigM⟩
      exact ⟨sigmaR.functor.mapIso e1 ≪≫ eSigM ≪≫ (functorPow tauR.functor m).mapIso hSigY⟩
    intro i; fin_cases i
    · exact hFix6 FR ER hTau6F.some eSE 2
    · exact hFix6 FR ER hTau6F.some eSE 3
    · exact hFix6 ER FR hTau6E.some eSF 1
    · exact hFix6 FR ER hTau6F.some eSE 4
    · exact hFix6 ER FR hTau6E.some eSF 2
    · exact hFix6 ER FR hTau6E.some eSF 3
  rcases hTrivOfFixC6 Φ_aut hΦ_tri hΦ_shift hΦ_DG hΦ_fix with ⟨eΦ⟩
  -- Deduce ALL remaining 4 functor isomorphisms purely algebraically from `eTauS1`, `eΦ`, `eSig2`!
  -- (1) `tauR^6 ≅ sigmaR ⋙ [11]`
  have eTau6 : functorPow tauR.functor 6 ≅ sigmaR.functor ⋙ shiftFunctor ℛ.FullSubcategory (11 : ℤ) := by
    have e1 : functorPow tauR.functor 6 ⋙ shiftFunctor ℛ.FullSubcategory (-11 : ℤ) ≅ sigmaR.functor :=
      (Functor.rightUnitor _).symm ≪≫
        whiskerLeftIso (functorPow tauR.functor 6 ⋙ shiftFunctor _ (-11 : ℤ)) eSig2.symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        whiskerRightIso ((Functor.associator _ _ _) ≪≫ eΦ) sigmaR.functor ≪≫
        Functor.leftUnitor _
    exact (Functor.rightUnitor _).symm ≪≫
      whiskerLeftIso (functorPow tauR.functor 6) (shiftFunctorCompIsoId _ (-11) 11 (by omega)).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      whiskerRightIso e1 (shiftFunctor _ (11 : ℤ))
  -- (2) `tauR^{12} ≅ [22]` (square `eTau6`!)
  have eTau12 : functorPow tauR.functor 12 ≅ shiftFunctor ℛ.FullSubcategory (22 : ℤ) :=
    (functorPow_add_iso tauR.functor 6 6) ≪≫
      whiskerRightIso eTau6 _ ≪≫
      whiskerLeftIso _ eTau6 ≪≫
      Functor.associator _ _ _ ≪≫
      whiskerLeftIso sigmaR.functor
        ((Functor.associator _ _ _).symm ≪≫
          whiskerRightIso (sigmaR.functor.commShiftIso (11 : ℤ)) (shiftFunctor _ (11 : ℤ)) ≪≫
          Functor.associator _ _ _) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      whiskerRightIso eSig2 _ ≪≫
      Functor.leftUnitor _ ≪≫
      (shiftFunctorAdd' _ 11 11 22 rfl).symm
  -- Helper: `(F ⋙ [1])^n ≅ F^n ⋙ [n]` for any functor `F` with `[F.CommShift ℤ]`!
  have hPowShift : ∀ (F : ℛ.FullSubcategory ⥤ ℛ.FullSubcategory) [F.CommShift ℤ] (n : ℕ),
      functorPow (F ⋙ shiftFunctor ℛ.FullSubcategory (1 : ℤ)) n ≅
        functorPow F n ⋙ shiftFunctor ℛ.FullSubcategory (n : ℤ) := by
    intro F _ n
    induction n with
    | zero => exact (shiftFunctorZero _ ℤ).symm ≪≫ (Functor.leftUnitor _).symm
    | succ n ihn =>
      exact whiskerRightIso ihn (F ⋙ shiftFunctor _ (1 : ℤ)) ≪≫
        Functor.associator _ _ _ ≪≫
        whiskerLeftIso (functorPow F n)
          ((Functor.associator _ _ _).symm ≪≫
            whiskerRightIso (F.commShiftIso (n : ℤ)) (shiftFunctor _ (1 : ℤ)) ≪≫
            Functor.associator _ _ _ ≪≫
            whiskerLeftIso F (shiftFunctorAdd' _ (n : ℤ) 1 ((n + 1 : ℕ) : ℤ) (by omega)).symm) ≪≫
        (Functor.associator _ _ _).symm
  -- (3) `serreR^6 ≅ sigmaR ⋙ [5]` (from `eTau6` and `functorPow_iso eTauS1 6`!)
  have eSerre6 : functorPow serreR.equiv.functor 6 ≅
      sigmaR.functor ⋙ shiftFunctor ℛ.FullSubcategory (5 : ℤ) := by
    have eS6_6 : functorPow serreR.equiv.functor 6 ⋙ shiftFunctor ℛ.FullSubcategory (6 : ℤ) ≅
        sigmaR.functor ⋙ shiftFunctor ℛ.FullSubcategory (11 : ℤ) :=
      (hPowShift serreR.equiv.functor 6).symm ≪≫ (functorPow_iso eTauS1 6).symm ≪≫ eTau6
    exact (Functor.rightUnitor _).symm ≪≫
      whiskerLeftIso (functorPow serreR.equiv.functor 6) (shiftFunctorCompIsoId _ 6 (-6) (by omega)).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      whiskerRightIso eS6_6 (shiftFunctor _ (-6 : ℤ)) ≪≫
      Functor.associator _ _ _ ≪≫
      whiskerLeftIso sigmaR.functor (shiftFunctorAdd' _ 11 (-6) 5 (by omega)).symm
  -- (4) `serreR^{12} ≅ [10]` (square `eSerre6`!)
  have eSerre12 : functorPow serreR.equiv.functor 12 ≅ shiftFunctor ℛ.FullSubcategory (10 : ℤ) :=
    (functorPow_add_iso serreR.equiv.functor 6 6) ≪≫
      whiskerRightIso eSerre6 _ ≪≫
      whiskerLeftIso _ eSerre6 ≪≫
      Functor.associator _ _ _ ≪≫
      whiskerLeftIso sigmaR.functor
        ((Functor.associator _ _ _).symm ≪≫
          whiskerRightIso (sigmaR.functor.commShiftIso (5 : ℤ)) (shiftFunctor _ (5 : ℤ)) ≪≫
          Functor.associator _ _ _) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      whiskerRightIso eSig2 _ ≪≫
      Functor.leftUnitor _ ≪≫
      (shiftFunctorAdd' _ 5 5 10 rfl).symm
  exact ⟨⟨hEF, hFE, hPowers⟩,
         ⟨⟨eTauS1⟩, ⟨eTau6⟩, ⟨eTau12⟩, ⟨eSerre6⟩, ⟨eSerre12⟩, hTau6F, hTau6E⟩,
         ⟨hC6_full, ⟨T_col, hT_full, hT_strong, hEndIso⟩, hEquivDbE6⟩⟩

end Theorem12Proof

end E6Adjoint.Proofs.Section5
