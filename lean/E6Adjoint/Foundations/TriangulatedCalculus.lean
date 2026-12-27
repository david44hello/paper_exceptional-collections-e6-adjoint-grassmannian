-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Foundations.TriangulatedSOD
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-!
# Shared Triangulated, Filtration, Ext-Vanishing, Mutation, and Fullness Calculus

Shared reusable foundation for derived-category exceptional collection proofs, built
directly on `E6Adjoint.Foundations.TriangulatedSOD` in pure Mathlib `v4.37.1` (complete proofs,
only Lean's standard kernel foundations).

## Main Proved Results
1. **Ext-vanishing calculus across distinguished triangles:**
   - `extVanish_right_of_distTriangle`, `extVanish_left_of_distTriangle`
   - `extIsoShiftOfDistTriangleMidZero` (connecting shift iso `Ext^p(W, C) ≃ₗ[k] Ext^{p+1}(W, A)` when `Ext^•(W, B) = 0`)
   - `extVanish_right_of_connecting_bijective`, `extVanish_left_of_connecting_bijective`
2. **Karoubian / retract closure & finite Postnikov filtrations:**
   - `mem_of_retract_of_rightAdmissible`, `mem_of_biprod_left`, `mem_of_biprod_right`
   - `HasFiniteFiltration`, `mem_of_hasFiniteFiltration`, `mem_of_single_missing_piece`
3. **Semiorthogonality, autoequivalence invariance, mutations, and Lefschetz minimality:**
   - `isSemiorthogonalSequence_triangulatedSpan`
   - `isAutoEquivInvariant_triangulatedSpan`
   - `iterate_twistProp_triangulatedSpan`
   - `rightMutationObj_iso_of_extVanish_generators`
   - `isMinimalLefschetz_of_block_bound`
   - `full_of_contains_sub_and_orth_gen`
-/

noncomputable section

set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits Pretriangulated
open scoped ZeroObject
open E6Adjoint.Triangulated

namespace E6Adjoint.TriangulatedCalculus

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-! ### 1. `ExtVanish` and Distinguished-Triangle Long Exact Sequence Calculus -/

/-- Shorthand for `Ext^n_C(X, Y) = Hom_C(X, Y[n]) = 0` for all `n : ℤ`. -/
def ExtVanish (X Y : C) : Prop :=
  ∀ n : ℤ, Subsingleton (X ⟶ Y⟦n⟧)

lemma extVanish_iff_forall_eq_zero {X Y : C} :
    ExtVanish X Y ↔ ∀ (n : ℤ) (f : X ⟶ Y⟦n⟧), f = 0 := by
  constructor
  · intro h n f
    have : Subsingleton (X ⟶ Y⟦n⟧) := h n
    exact Subsingleton.elim f 0
  · intro h n
    exact subsingleton_of_forall_eq 0 (h n)

lemma extVanish_zero_left (Y : C) : ExtVanish (0 : C) Y :=
  extVanish_iff_forall_eq_zero.mpr fun _ f => (isZero_zero C).eq_of_src f 0

lemma extVanish_zero_right (X : C) : ExtVanish X (0 : C) :=
  extVanish_iff_forall_eq_zero.mpr fun n f =>
    ((shiftFunctor C n).map_isZero (isZero_zero C)).eq_of_tgt f 0

lemma extVanish_of_iso_left {X X' Y : C} (e : X ≅ X') (h : ExtVanish X Y) : ExtVanish X' Y :=
  extVanish_iff_forall_eq_zero.mpr fun n f => by
    have h0 : e.hom ≫ f = 0 := (extVanish_iff_forall_eq_zero.mp h) n (e.hom ≫ f)
    exact (cancel_epi e.hom).mp (by simpa using h0)

lemma extVanish_of_iso_right {X Y Y' : C} (e : Y ≅ Y') (h : ExtVanish X Y) : ExtVanish X Y' :=
  extVanish_iff_forall_eq_zero.mpr fun n f => by
    have h0 : f ≫ (shiftFunctor C n).map e.inv = 0 :=
      (extVanish_iff_forall_eq_zero.mp h) n (f ≫ (shiftFunctor C n).map e.inv)
    have h1 : (f ≫ (shiftFunctor C n).map e.inv) ≫ (shiftFunctor C n).map e.hom = 0 := by
      rw [h0, zero_comp]
    simpa [Category.assoc, ← Functor.map_comp] using h1

lemma extVanish_shift_right {X Y : C} (d : ℤ) (h : ExtVanish X Y) : ExtVanish X (Y⟦d⟧) :=
  extVanish_iff_forall_eq_zero.mpr fun n f => by
    let g : X ⟶ Y⟦d + n⟧ := f ≫ (shiftFunctorAdd C d n).inv.app Y
    have hg : g = 0 := (extVanish_iff_forall_eq_zero.mp h) (d + n) g
    exact (cancel_mono ((shiftFunctorAdd C d n).inv.app Y)).mp (by simpa [g] using hg)

lemma extVanish_shift_left {X Y : C} (d : ℤ) (h : ExtVanish X Y) : ExtVanish (X⟦d⟧) Y :=
  extVanish_iff_forall_eq_zero.mpr fun n f => by
    let g : X ⟶ Y⟦n - d⟧ :=
      (shiftFunctorCompIsoId C d (-d) (by omega)).inv.app X ≫
      (shiftFunctor C (-d)).map f ≫
      (shiftFunctorAdd' C n (-d) (n - d) (by omega)).inv.app Y
    have hg : g = 0 := (extVanish_iff_forall_eq_zero.mp h) (n - d) g
    have h1 : (shiftFunctor C (-d)).map f ≫
        (shiftFunctorAdd' C n (-d) (n - d) (by omega)).inv.app Y = 0 :=
      (cancel_epi ((shiftFunctorCompIsoId C d (-d) (by omega)).inv.app X)).mp
        (by simpa [g, Category.assoc] using hg)
    have h2 : (shiftFunctor C (-d)).map f = 0 :=
      (cancel_mono ((shiftFunctorAdd' C n (-d) (n - d) (by omega)).inv.app Y)).mp
        (by simpa using h1)
    exact (shiftFunctor C (-d)).map_injective (by simpa using h2)

/-- An exact autoequivalence preserves `ExtVanish`. -/
lemma extVanish_of_equiv (Φ : C ≌ C) [Φ.functor.Additive] [Φ.functor.CommShift ℤ]
    {X Y : C} (h : ExtVanish X Y) : ExtVanish (Φ.functor.obj X) (Φ.functor.obj Y) :=
  extVanish_iff_forall_eq_zero.mpr fun n f => by
    let f' : Φ.functor.obj X ⟶ Φ.functor.obj (Y⟦n⟧) :=
      f ≫ ((Φ.functor.commShiftIso n).app Y).inv
    have h0 : Φ.functor.preimage f' = 0 :=
      (extVanish_iff_forall_eq_zero.mp h) n (Φ.functor.preimage f')
    have hf' : f' = 0 := by
      have := congrArg Φ.functor.map h0
      simpa [Functor.map_preimage] using this
    exact (cancel_mono (((Φ.functor.commShiftIso n).app Y).inv)).mp (by simpa [f'] using hf')

/-- Shifting a distinguished triangle `T` by `n : ℤ` preserves `ExtVanish` in the right variable:
if `Ext^•(W, T.obj₁) = 0` and `Ext^•(W, T.obj₃) = 0`, then `Ext^•(W, T.obj₂) = 0`. -/
theorem extVanish_right_of_distTriangle {W : C} {T : Triangle C} (hT : T ∈ distTriang C)
    (h1 : ExtVanish W T.obj₁) (h3 : ExtVanish W T.obj₃) : ExtVanish W T.obj₂ :=
  extVanish_iff_forall_eq_zero.mpr fun n f => by
    have hTn : (Triangle.shiftFunctor C n).obj T ∈ distTriang C :=
      Triangle.shift_distinguished T hT n
    have hf3 : f ≫ ((Triangle.shiftFunctor C n).obj T).mor₂ = 0 :=
      (extVanish_iff_forall_eq_zero.mp h3) n _
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hTn f hf3
    have hg0 : g = 0 := (extVanish_iff_forall_eq_zero.mp h1) n g
    rw [hg, hg0, zero_comp]

/-- Contravariant version: if `Ext^•(T.obj₁, W) = 0` and `Ext^•(T.obj₃, W) = 0`, then
`Ext^•(T.obj₂, W) = 0`. -/
theorem extVanish_left_of_distTriangle {W : C} {T : Triangle C} (hT : T ∈ distTriang C)
    (h1 : ExtVanish T.obj₁ W) (h3 : ExtVanish T.obj₃ W) : ExtVanish T.obj₂ W :=
  extVanish_iff_forall_eq_zero.mpr fun n f => by
    have hf1 : T.mor₁ ≫ f = 0 := (extVanish_iff_forall_eq_zero.mp h1) n (T.mor₁ ≫ f)
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT f hf1
    have hg0 : g = 0 := (extVanish_iff_forall_eq_zero.mp h3) n g
    rw [hg, hg0, comp_zero]

theorem extVanish_third_right_of_distTriangle {W : C} {T : Triangle C} (hT : T ∈ distTriang C)
    (h1 : ExtVanish W T.obj₁) (h2 : ExtVanish W T.obj₂) : ExtVanish W T.obj₃ :=
  extVanish_right_of_distTriangle (rot_of_distTriang T hT) h2 (extVanish_shift_right 1 h1)

theorem extVanish_first_right_of_distTriangle {W : C} {T : Triangle C} (hT : T ∈ distTriang C)
    (h2 : ExtVanish W T.obj₂) (h3 : ExtVanish W T.obj₃) : ExtVanish W T.obj₁ :=
  extVanish_right_of_distTriangle (inv_rot_of_distTriang T hT) (extVanish_shift_right (-1) h3) h2

theorem extVanish_third_left_of_distTriangle {W : C} {T : Triangle C} (hT : T ∈ distTriang C)
    (h1 : ExtVanish T.obj₁ W) (h2 : ExtVanish T.obj₂ W) : ExtVanish T.obj₃ W :=
  extVanish_left_of_distTriangle (rot_of_distTriang T hT) h2 (extVanish_shift_left 1 h1)

theorem extVanish_first_left_of_distTriangle {W : C} {T : Triangle C} (hT : T ∈ distTriang C)
    (h2 : ExtVanish T.obj₂ W) (h3 : ExtVanish T.obj₃ W) : ExtVanish T.obj₁ W :=
  extVanish_left_of_distTriangle (inv_rot_of_distTriang T hT) (extVanish_shift_left (-1) h3) h2

/-- **Connecting Shift Isomorphism (`Ext^p(W, C) ≃ₗ[k] Ext^{p+1}(W, A)` when `Ext^•(W, B) = 0`):**
exact lemma for Lemma 3.2 of the paper (`M₂` monad: `Ext^p(T̃(t), T̃) ≃ Ext^{p+1}(T̃(t), 𝒵₂)`). -/
def extIsoShiftOfDistTriangleMidZero (k : Type*) [Field k] [Linear k C]
    {W : C} {T : Triangle C} (hT : T ∈ distTriang C)
    (h2 : ExtVanish W T.obj₂) (p : ℤ) :
    (W ⟶ T.obj₃⟦p⟧) ≃ₗ[k] (W ⟶ T.obj₁⟦p + 1⟧) := by
  have hTp : (Triangle.shiftFunctor C p).obj T ∈ distTriang C :=
    Triangle.shift_distinguished T hT p
  let iso1 : ((Triangle.shiftFunctor C p).obj T).obj₁⟦(1 : ℤ)⟧ ≅ T.obj₁⟦p + 1⟧ :=
    (shiftFunctorAdd C p 1).symm.app T.obj₁
  let toLin : (W ⟶ T.obj₃⟦p⟧) →ₗ[k] (W ⟶ T.obj₁⟦p + 1⟧) :=
    { toFun := fun f => f ≫ ((Triangle.shiftFunctor C p).obj T).mor₃ ≫ iso1.hom
      map_add' := fun f g => by simp [Preadditive.add_comp, Category.assoc]
      map_smul' := fun c f => by
        change (c • f) ≫ (((Triangle.shiftFunctor C p).obj T).mor₃ ≫ iso1.hom) =
          c • (f ≫ (((Triangle.shiftFunctor C p).obj T).mor₃ ≫ iso1.hom))
        exact Linear.smul_comp _ _ _ c f _ }
  refine LinearEquiv.ofBijective toLin ⟨?_, ?_⟩
  · intro f g hfg
    apply sub_eq_zero.mp
    have hdiff : toLin (f - g) = 0 := by rw [map_sub, hfg, sub_self]
    have h3 : (f - g) ≫ ((Triangle.shiftFunctor C p).obj T).mor₃ = 0 := by
      have h' : ((f - g) ≫ ((Triangle.shiftFunctor C p).obj T).mor₃) ≫ iso1.hom = 0 := by
        simpa [toLin, Category.assoc] using hdiff
      exact (cancel_mono iso1.hom).mp (by simpa using h')
    obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₃ _ hTp (f - g) h3
    have hu0 : u = 0 := (extVanish_iff_forall_eq_zero.mp h2) p u
    rw [hu, hu0, zero_comp]
  · intro y
    let y' : W ⟶ ((Triangle.shiftFunctor C p).obj T).obj₁⟦(1 : ℤ)⟧ := y ≫ iso1.inv
    have hcomp : y' ≫ (((Triangle.shiftFunctor C p).obj T).mor₁)⟦(1 : ℤ)⟧' = 0 := by
      have h0 : (y' ≫ (((Triangle.shiftFunctor C p).obj T).mor₁)⟦(1 : ℤ)⟧') ≫
          (shiftFunctorAdd C p 1).inv.app T.obj₂ = 0 :=
        (extVanish_iff_forall_eq_zero.mp h2) (p + 1) _
      exact (cancel_mono ((shiftFunctorAdd C p 1).inv.app T.obj₂)).mp (by simpa using h0)
    obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₁ _ hTp y' hcomp
    refine ⟨f, ?_⟩
    change f ≫ ((Triangle.shiftFunctor C p).obj T).mor₃ ≫ iso1.hom = y
    rw [← Category.assoc, ← hf]
    simp [y']

/-- **Connecting-Isomorphism Vanishing Criterion (`Ext^•(W, B) = 0`):**
for a distinguished triangle `A → B → C → A[1]`, if `Ext^p(W, A) = 0` for `p ≠ 1`,
`Ext^p(W, C) = 0` for `p ≠ 0`, and the connecting map `f ↦ f ≫ T.mor₃ : (W ⟶ C) → (W ⟶ A[1])`
is bijective, then `Ext^•(W, B) = 0`.
Exact tool for Lemma 3.2 of the paper (`Ext^•(T̃_X, 𝒪_X) = 0`) and Lemma 3.3 (`Ext^•(𝒮^{kω₁}(1-k), T̃_X) = 0`). -/
theorem extVanish_right_of_connecting_bijective {W : C} {T : Triangle C} (hT : T ∈ distTriang C)
    (hA : ∀ p : ℤ, p ≠ 1 → Subsingleton (W ⟶ T.obj₁⟦p⟧))
    (hC : ∀ p : ℤ, p ≠ 0 → Subsingleton (W ⟶ T.obj₃⟦p⟧))
    (hConn : Function.Bijective (fun f : W ⟶ T.obj₃ => f ≫ T.mor₃)) :
    ExtVanish W T.obj₂ :=
  extVanish_iff_forall_eq_zero.mpr fun p f => by
    have hTp : (Triangle.shiftFunctor C p).obj T ∈ distTriang C :=
      Triangle.shift_distinguished T hT p
    by_cases hp0 : p = 0
    · subst hp0
      let iso1 : T.obj₁⟦(0 : ℤ)⟧ ≅ T.obj₁ := (shiftFunctorZero C ℤ).app T.obj₁
      let iso2 : T.obj₂⟦(0 : ℤ)⟧ ≅ T.obj₂ := (shiftFunctorZero C ℤ).app T.obj₂
      let f0 : W ⟶ T.obj₂ := f ≫ iso2.hom
      have hcomp : (f0 ≫ T.mor₂) ≫ T.mor₃ = 0 := by
        rw [Category.assoc, comp_distTriang_mor_zero₂₃ T hT, comp_zero]
      have hf2 : f0 ≫ T.mor₂ = 0 := hConn.1 (by simpa using hcomp)
      obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ T hT f0 hf2
      have hSubA0 : Subsingleton (W ⟶ T.obj₁⟦(0 : ℤ)⟧) := hA 0 (by omega)
      have hg0 : g ≫ iso1.inv = 0 := @Subsingleton.elim _ hSubA0 _ 0
      have hg0' : g = 0 := (cancel_mono iso1.inv).mp (by simpa using hg0)
      have hf0 : f0 = 0 := by rw [hg, hg0', zero_comp]
      exact (cancel_mono iso2.hom).mp (by simpa [f0] using hf0)
    · have hSubCp : Subsingleton (W ⟶ T.obj₃⟦p⟧) := hC p hp0
      have hf3 : f ≫ ((Triangle.shiftFunctor C p).obj T).mor₂ = 0 := @Subsingleton.elim _ hSubCp _ 0
      obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hTp f hf3
      by_cases hp1 : p = 1
      · subst hp1
        obtain ⟨u, hu⟩ := hConn.2 g
        have hcomp : u ≫ T.mor₃ ≫ T.mor₁⟦(1 : ℤ)⟧' = 0 := by
          rw [comp_distTriang_mor_zero₃₁ T hT, comp_zero]
        have hmor1 : ((Triangle.shiftFunctor C (1 : ℤ)).obj T).mor₁ = -(T.mor₁⟦(1 : ℤ)⟧') := by
          simp [Triangle.shiftFunctor]
        rw [hg, ← hu, hmor1, Preadditive.comp_neg]
        dsimp only
        rw [Category.assoc, comp_distTriang_mor_zero₃₁ T hT, comp_zero, neg_zero]
      · have hSubAp : Subsingleton (W ⟶ T.obj₁⟦p⟧) := hA p hp1
        have hg0 : g = 0 := @Subsingleton.elim _ hSubAp _ 0
        rw [hg, hg0, zero_comp]

/-- Contravariant dual of `extVanish_right_of_connecting_bijective`:
for a distinguished triangle `A → B → C → A[1]`, if `Ext^p(A, W) = 0` for `p ≠ 0`,
`Ext^p(C, W) = 0` for `p ≠ 1`, and the connecting map `g ↦ T.mor₃ ≫ g⟦1⟧ : (A ⟶ W) → (C ⟶ W[1])`
is bijective, then `Ext^•(B, W) = 0`. -/
theorem extVanish_left_of_connecting_bijective {W : C} {T : Triangle C} (hT : T ∈ distTriang C)
    (hA : ∀ p : ℤ, p ≠ 0 → Subsingleton (T.obj₁ ⟶ W⟦p⟧))
    (hC : ∀ p : ℤ, p ≠ 1 → Subsingleton (T.obj₃ ⟶ W⟦p⟧))
    (hConn : Function.Bijective (fun g : T.obj₁ ⟶ W => T.mor₃ ≫ g⟦(1 : ℤ)⟧')) :
    ExtVanish T.obj₂ W :=
  extVanish_iff_forall_eq_zero.mpr fun p f => by
    by_cases hp0 : p = 0
    · subst hp0
      let isoW : W⟦(0 : ℤ)⟧ ≅ W := (shiftFunctorZero C ℤ).app W
      let f0 : T.obj₂ ⟶ W := f ≫ isoW.hom
      have hcomp : T.mor₃ ≫ (T.mor₁ ≫ f0)⟦(1 : ℤ)⟧' = 0 := by
        rw [Functor.map_comp, ← Category.assoc, comp_distTriang_mor_zero₃₁ T hT, zero_comp]
      have hf1 : T.mor₁ ≫ f0 = 0 := hConn.1 (by simpa using hcomp)
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT f0 hf1
      have hSubC0 : Subsingleton (T.obj₃ ⟶ W⟦(0 : ℤ)⟧) := hC 0 (by omega)
      have hg0 : g ≫ isoW.inv = 0 := @Subsingleton.elim _ hSubC0 _ 0
      have hg0' : g = 0 := (cancel_mono isoW.inv).mp (by simpa using hg0)
      have hf0 : f0 = 0 := by rw [hg, hg0', comp_zero]
      exact (cancel_mono isoW.hom).mp (by simpa [f0] using hf0)
    · have hSubAp : Subsingleton (T.obj₁ ⟶ W⟦p⟧) := hA p hp0
      have hf1 : T.mor₁ ≫ f = 0 := @Subsingleton.elim _ hSubAp _ 0
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT f hf1
      by_cases hp1 : p = 1
      · subst hp1
        obtain ⟨u, hu⟩ := hConn.2 g
        rw [hg, ← hu, ← Category.assoc, comp_distTriang_mor_zero₂₃ T hT, zero_comp]
      · have hSubCp : Subsingleton (T.obj₃ ⟶ W⟦p⟧) := hC p hp1
        have hg0 : g = 0 := @Subsingleton.elim _ hSubCp _ 0
        rw [hg, hg0, comp_zero]

/-! ### 2. Retract (Karoubian / Direct-Summand) Closure of Admissible Subcategories -/

/-- **Proved Karoubian / Retract Closure:** any right-admissible triangulated subcategory `A ⊆ C`
is closed under retracts (in particular, direct summands!). -/
theorem mem_of_retract_of_rightAdmissible {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : RightAdmissibleData A) {X Y : C} (s : Y ⟶ X) (r : X ⟶ Y)
    (hsr : s ≫ r = 𝟙 Y) (hX : A X) : A Y := by
  set T := leftMutationTriangle hA Y
  have hT : T ∈ distTriang C := leftMutationTriangle_distinguished hA Y
  have hOrth : A.rightOrthogonal T.obj₃ := leftMutationObj_mem_rightOrthogonal hA Y
  have hr0 : r ≫ T.mor₂ = 0 := hOrth (r ≫ T.mor₂) hX
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ T hT r hr0
  let sg : Y ⟶ A.ι.obj (hA.rightAdj.obj Y) := s ≫ g
  have hsec' : sg ≫ hA.adj.counit.app Y = 𝟙 Y := by
    have h1 : (s ≫ g) ≫ T.mor₁ = s ≫ (g ≫ T.mor₁) := Category.assoc s g T.mor₁
    exact h1.trans ((congrArg (s ≫ ·) hg.symm).trans hsr)
  have hmem : A (A.ι.obj (hA.rightAdj.obj Y)) := (hA.rightAdj.obj Y).property
  have huniq := rightAdmissible_counit_factor hA hmem (hA.adj.counit.app Y)
  have hret : hA.adj.counit.app Y ≫ sg = 𝟙 (A.ι.obj (hA.rightAdj.obj Y)) :=
    huniq.unique (by
      change (hA.adj.counit.app Y ≫ sg) ≫ hA.adj.counit.app Y = hA.adj.counit.app Y
      rw [Category.assoc]
      have : sg ≫ hA.adj.counit.app Y = 𝟙 ((𝟭 C).obj Y) := hsec'
      rw [this, Category.comp_id])
      (Category.id_comp _)
  have hIso : IsIso (hA.adj.counit.app Y) := ⟨⟨sg, hret, hsec'⟩⟩
  exact A.prop_of_iso (@asIso _ _ _ _ (hA.adj.counit.app Y) hIso) hmem

/-- Direct-summand closure corollary for binary biproducts in a right-admissible subcategory. -/
theorem mem_of_biprod_left {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : RightAdmissibleData A) {X Y : C} [HasBinaryBiproduct X Y]
    (hXY : A (X ⊞ Y)) : A X :=
  mem_of_retract_of_rightAdmissible hA biprod.inl biprod.fst biprod.inl_fst hXY

theorem mem_of_biprod_right {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : RightAdmissibleData A) {X Y : C} [HasBinaryBiproduct X Y]
    (hXY : A (X ⊞ Y)) : A Y :=
  mem_of_retract_of_rightAdmissible hA biprod.inr biprod.snd biprod.inr_snd hXY

/-! ### 3. Finite Postnikov Filtrations & Single-Missing-Piece Deduction -/

/-- A finite Postnikov filtration of `X : C` with associated graded list `grs : List C`:
- `[]`: `IsZero X`
- `g :: rest`: there is a distinguished triangle `Y ⟶ X ⟶ g ⟶ Y[1]` where `Y` has a finite
  filtration with graded list `rest`. -/
inductive HasFiniteFiltration : C → List C → Prop
  | nil {X : C} (hX : IsZero X) : HasFiniteFiltration X []
  | cons {X Y g : C} {rest : List C} (T : Triangle C)
      (hT : T ∈ distTriang C) (h1 : T.obj₁ = Y) (h2 : T.obj₂ = X) (h3 : T.obj₃ = g)
      (hY : HasFiniteFiltration Y rest) :
      HasFiniteFiltration X (g :: rest)

lemma prop_of_distTriang {P : ObjectProperty C}
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (T : Triangle C) (hT : T ∈ distTriang C) (h1 : P T.obj₁) (h3 : P T.obj₃) : P T.obj₂ := by
  have h := ObjectProperty.IsTriangulatedClosed₂.ext₂' T hT h1 h3
  rwa [P.isoClosure_eq_self] at h

lemma HasFiniteFiltration.singleton (X : C) : HasFiniteFiltration X [X] := by
  let T : Triangle C := Triangle.mk (0 : (0 : C) ⟶ X) (𝟙 X) (0 : X ⟶ (0 : C)⟦(1 : ℤ)⟧)
  have hT : T ∈ distTriang C := by
    have hrot : (contractibleTriangle X).invRotate ∈ distTriang C :=
      inv_rot_of_distTriang _ (contractible_distinguished X)
    refine isomorphic_distinguished (contractibleTriangle X).invRotate hrot T ?_
    let zIso : (0 : C) ≅ ((0 : C)⟦(-1 : ℤ)⟧) :=
      (isZero_zero C).iso ((shiftFunctor C (-1 : ℤ)).map_isZero (isZero_zero C))
    refine Triangle.isoMk T (contractibleTriangle X).invRotate
      zIso (Iso.refl X) (Iso.refl X) ?_ ?_ ?_
    · exact (isZero_zero C).eq_of_src _ _
    · simp [T, Triangle.invRotate, contractibleTriangle]
    · exact ((shiftFunctor C (1 : ℤ)).map_isZero
        ((shiftFunctor C (-1 : ℤ)).map_isZero (isZero_zero C))).eq_of_tgt _ _
  exact HasFiniteFiltration.cons T hT rfl rfl rfl (HasFiniteFiltration.nil (isZero_zero C))

/-- **Postnikov Filtration Closure:** if every associated graded piece of a finite filtration
of `X` lies in a triangulated iso-closed subcategory `P`, then `X ∈ P`. -/
theorem mem_of_hasFiniteFiltration {P : ObjectProperty C}
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    {X : C} {grs : List C} (hF : HasFiniteFiltration X grs)
    (hMem : ∀ g ∈ grs, P g) : P X := by
  induction hF with
  | nil hX => exact P.prop_of_isZero hX
  | @cons X Y g rest T hT h1 h2 h3 _ ih =>
    have hY : P Y := ih fun a ha => hMem a (List.mem_cons_of_mem g ha)
    have hg : P g := hMem g List.mem_cons_self
    subst h1 h2 h3
    exact prop_of_distTriang T hT hY hg

/-- **Single-Missing-Piece / End-Term Deduction:** if `X ∈ P` has a finite filtration `grs`
in which every piece except the single index `idx` lies in `P`, then `grs[idx] ∈ P`!
Exact engine for Rules `(R2)`, `(R3)`, and `(R4)` (Cayley-plane single-multiplicity transfer). -/
theorem mem_of_single_missing_piece {P : ObjectProperty C}
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    {X : C} {grs : List C} (hF : HasFiniteFiltration X grs)
    (hX : P X) (idx : Fin grs.length)
    (hOthers : ∀ j : Fin grs.length, j ≠ idx → P grs[j]) :
    P grs[idx] := by
  induction hF with
  | nil _ => exact Fin.elim0 idx
  | @cons X Y g rest T hT h1 h2 h3 hY ih =>
    cases idx using Fin.cases with
    | zero =>
      have hRest : ∀ a ∈ rest, P a := by
        intro a ha
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
        have hne : (⟨k + 1, Nat.succ_lt_succ hk⟩ : Fin (g :: rest).length) ≠ 0 := by simp
        exact hOthers ⟨k + 1, Nat.succ_lt_succ hk⟩ hne
      have hPY : P Y := mem_of_hasFiniteFiltration hY hRest
      subst h1 h2 h3
      have hrot := rot_of_distTriang T hT
      have hPY1 : P (T.obj₁⟦(1 : ℤ)⟧) := P.le_shift 1 T.obj₁ hPY
      exact prop_of_distTriang T.rotate hrot hX hPY1
    | succ k =>
      have hg : P g := hOthers 0 (Fin.succ_ne_zero k).symm
      have hPY : P Y := by
        subst h1 h2 h3
        have hinv := inv_rot_of_distTriang T hT
        have hg1 : P (T.obj₃⟦(-1 : ℤ)⟧) := P.le_shift (-1) T.obj₃ hg
        exact prop_of_distTriang T.invRotate hinv hg1 hX
      exact ih hPY k fun j hj => by
        have hne : j.succ ≠ k.succ := fun h => hj (Fin.succ_injective _ h)
        exact hOthers j.succ hne

/-- `ExtVanish` propagation across a finite filtration (right variable). -/
theorem extVanish_right_of_hasFiniteFiltration {W X : C} {grs : List C}
    (hF : HasFiniteFiltration X grs) (hMem : ∀ g ∈ grs, ExtVanish W g) :
    ExtVanish W X := by
  induction hF with
  | nil hX => exact extVanish_of_iso_right hX.isoZero.symm (extVanish_zero_right W)
  | @cons X Y g rest T hT h1 h2 h3 _ ih =>
    subst h1 h2 h3
    exact extVanish_right_of_distTriangle hT
      (ih fun a ha => hMem a (List.mem_cons_of_mem _ ha))
      (hMem _ List.mem_cons_self)

/-- `ExtVanish` propagation across a finite filtration (left variable). -/
theorem extVanish_left_of_hasFiniteFiltration {W X : C} {grs : List C}
    (hF : HasFiniteFiltration X grs) (hMem : ∀ g ∈ grs, ExtVanish g W) :
    ExtVanish X W := by
  induction hF with
  | nil hX => exact extVanish_of_iso_left hX.isoZero.symm (extVanish_zero_left W)
  | @cons X Y g rest T hT h1 h2 h3 _ ih =>
    subst h1 h2 h3
    exact extVanish_left_of_distTriangle hT
      (ih fun a ha => hMem a (List.mem_cons_of_mem _ ha))
      (hMem _ List.mem_cons_self)

/-! ### 4. Semiorthogonality, Autoequivalence Invariance, and Mutations -/

/-- The property `X ↦ ExtVanish X Y` is triangulated and closed under isomorphisms. -/
def leftOrthAllShifts (Y : C) : ObjectProperty C := fun X => ExtVanish X Y

instance leftOrthAllShifts_isClosedUnderIsomorphisms (Y : C) :
    (leftOrthAllShifts Y).IsClosedUnderIsomorphisms where
  of_iso e hX := extVanish_of_iso_left e hX

instance leftOrthAllShifts_containsZero (Y : C) :
    (leftOrthAllShifts Y).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, extVanish_zero_left Y⟩

instance leftOrthAllShifts_isStableUnderShift (Y : C) :
    (leftOrthAllShifts Y).IsStableUnderShift ℤ where
  isStableUnderShiftBy d := ⟨fun _ hX => extVanish_shift_left d hX⟩

instance leftOrthAllShifts_isTriangulatedClosed₂ (Y : C) :
    (leftOrthAllShifts Y).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' fun _T hT h1 h3 =>
    extVanish_left_of_distTriangle hT h1 h3

instance leftOrthAllShifts_isTriangulated (Y : C) :
    (leftOrthAllShifts Y).IsTriangulated where

/-- Dual: `Y ↦ ExtVanish X Y` is triangulated and closed under isomorphisms. -/
def rightOrthAllShifts (X : C) : ObjectProperty C := fun Y => ExtVanish X Y

instance rightOrthAllShifts_isClosedUnderIsomorphisms (X : C) :
    (rightOrthAllShifts X).IsClosedUnderIsomorphisms where
  of_iso e hY := extVanish_of_iso_right e hY

instance rightOrthAllShifts_containsZero (X : C) :
    (rightOrthAllShifts X).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, extVanish_zero_right X⟩

instance rightOrthAllShifts_isStableUnderShift (X : C) :
    (rightOrthAllShifts X).IsStableUnderShift ℤ where
  isStableUnderShiftBy d := ⟨fun _ hY => extVanish_shift_right d hY⟩

instance rightOrthAllShifts_isTriangulatedClosed₂ (X : C) :
    (rightOrthAllShifts X).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' fun _T hT h1 h3 =>
    extVanish_right_of_distTriangle hT h1 h3

instance rightOrthAllShifts_isTriangulated (X : C) :
    (rightOrthAllShifts X).IsTriangulated where

/-- If `ExtVanish y x` holds for all generators `x ∈ S₁`, `y ∈ S₂`, then `ExtVanish Y X`
holds for all `X ∈ triangulatedSpan S₁`, `Y ∈ triangulatedSpan S₂`. -/
theorem extVanish_triangulatedSpan {S₁ S₂ : ObjectProperty C}
    (h : ∀ x y : C, S₁ x → S₂ y → ExtVanish y x)
    {X Y : C} (hX : triangulatedSpan S₁ X) (hY : triangulatedSpan S₂ Y) :
    ExtVanish Y X := by
  have hstep : ∀ x, S₁ x → triangulatedSpan S₂ ≤ leftOrthAllShifts x := fun x hx =>
    (triangulatedSpan_le_iff (P := S₂) (T := leftOrthAllShifts x)).mpr fun y hy => h x y hx hy
  have h2 : ∀ y, triangulatedSpan S₂ y → triangulatedSpan S₁ ≤ rightOrthAllShifts y :=
    fun y hy => (triangulatedSpan_le_iff (P := S₁) (T := rightOrthAllShifts y)).mpr fun x hx =>
      hstep x hx y hy
  exact h2 Y hY X hX

/-- **Generator Semiorthogonality Criterion:** `IsSemiorthogonalSequence` for `triangulatedSpan`
blocks follows directly from `ExtVanish` on generators! -/
theorem isSemiorthogonalSequence_triangulatedSpan {m : ℕ} (S : Fin m → ObjectProperty C)
    (h : ∀ i j : Fin m, i < j → ∀ x y : C, S i x → S j y → ExtVanish y x) :
    IsSemiorthogonalSequence (fun i => triangulatedSpan (S i)) :=
  fun i j hij _X _Y hX hY n =>
    (extVanish_triangulatedSpan (h i j hij) hX hY) n

/-- Pullback of a triangulated iso-closed property along an exact functor is triangulated
and iso-closed. -/
def preimageProp {D : Type*} [Category D] (F : C ⥤ D) (P : ObjectProperty D) : ObjectProperty C :=
  fun X => P (F.obj X)

lemma preimageProp_isClosedUnderIsomorphisms {D : Type*} [Category D] (F : C ⥤ D)
    (P : ObjectProperty D) [P.IsClosedUnderIsomorphisms] :
    (preimageProp F P).IsClosedUnderIsomorphisms where
  of_iso e hX := P.prop_of_iso (F.mapIso e) hX

lemma preimageProp_containsZero {D : Type*} [Category D] [HasZeroObject D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (P : ObjectProperty D) [P.ContainsZero] [P.IsClosedUnderIsomorphisms] :
    (preimageProp F P).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, P.prop_of_isZero (F.map_isZero (isZero_zero C))⟩

lemma preimageProp_isStableUnderShift {D : Type*} [Category D] [HasShift D ℤ]
    (F : C ⥤ D) [F.CommShift ℤ] (P : ObjectProperty D)
    [P.IsStableUnderShift ℤ] [P.IsClosedUnderIsomorphisms] :
    (preimageProp F P).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun X hX =>
    P.prop_of_iso ((F.commShiftIso n).app X).symm (P.le_shift n _ hX)⟩

lemma preimageProp_isTriangulatedClosed₂ {D : Type*} [Category D] [HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (P : ObjectProperty D) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] :
    (preimageProp F P).IsTriangulatedClosed₂ := by
  have := preimageProp_isClosedUnderIsomorphisms F P
  exact ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h1 h3 =>
    prop_of_distTriang ((F.mapTriangle).obj T) (F.map_distinguished T hT) h1 h3

lemma preimageProp_isTriangulated {D : Type*} [Category D] [HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (F : C ⥤ D) [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]
    (P : ObjectProperty D) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] :
    (preimageProp F P).IsTriangulated := by
  have := preimageProp_containsZero F P
  have := preimageProp_isStableUnderShift F P
  have := preimageProp_isTriangulatedClosed₂ F P
  exact {}

/-- Exact autoequivalence invariance of `triangulatedSpan S` follows from invariance on `S`. -/
theorem isAutoEquivInvariant_triangulatedSpan (Φ : C ≌ C)
    [Φ.functor.Additive] [Φ.functor.CommShift ℤ] [Φ.functor.IsTriangulated]
    [Φ.inverse.Additive] [Φ.inverse.CommShift ℤ] [Φ.inverse.IsTriangulated]
    (S : ObjectProperty C)
    (hFwd : ∀ x : C, S x → triangulatedSpan S (Φ.functor.obj x))
    (hInv : ∀ x : C, S x → triangulatedSpan S (Φ.inverse.obj x)) :
    IsAutoEquivInvariant Φ (triangulatedSpan S) := by
  have := preimageProp_isClosedUnderIsomorphisms Φ.functor (triangulatedSpan S)
  have := preimageProp_isTriangulated Φ.functor (triangulatedSpan S)
  have := preimageProp_isClosedUnderIsomorphisms Φ.inverse (triangulatedSpan S)
  have := preimageProp_isTriangulated Φ.inverse (triangulatedSpan S)
  exact ⟨fun X hX => ((triangulatedSpan_le_iff (P := S) (T := preimageProp Φ.functor (triangulatedSpan S))).mpr hFwd) X hX,
    fun X hX => ((triangulatedSpan_le_iff (P := S) (T := preimageProp Φ.inverse (triangulatedSpan S))).mpr hInv) X hX⟩

/-- `twistProp T` coincides with `triangulatedSpan` of the `T.functor`-shifted generators! -/
theorem iterate_twistProp_triangulatedSpan (T : C ≌ C)
    [T.functor.Additive] [T.functor.CommShift ℤ] [T.functor.IsTriangulated]
    [T.inverse.Additive] [T.inverse.CommShift ℤ] [T.inverse.IsTriangulated]
    (S : ObjectProperty C) (n : ℕ) (X : C) :
    Nat.iterate (twistProp T) n (triangulatedSpan S) X ↔
      triangulatedSpan (fun Y => ∃ s, S s ∧ Y = Nat.iterate T.functor.obj n s) X := by
  induction n generalizing X with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    constructor
    · intro hX
      exact ((triangulatedSpan_le_iff (P := S) (T := triangulatedSpan (fun Y => ∃ s, S s ∧ Y = s))).mpr
        fun s hs => le_triangulatedSpan _ s ⟨s, hs, rfl⟩) X hX
    · intro hX
      exact ((triangulatedSpan_le_iff (P := fun Y => ∃ s, S s ∧ Y = s) (T := triangulatedSpan S)).mpr
        fun Y ⟨s, hs, hY⟩ => hY ▸ le_triangulatedSpan S s hs) X hX
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change Nat.iterate (twistProp T) n (triangulatedSpan S) (T.inverse.obj X) ↔ _
    rw [ih (T.inverse.obj X)]
    set Sn : ObjectProperty C := fun Y => ∃ s, S s ∧ Y = Nat.iterate T.functor.obj n s
    set Sn1 : ObjectProperty C := fun Y => ∃ s, S s ∧ Y = Nat.iterate T.functor.obj (n + 1) s
    constructor
    · intro hX
      have := preimageProp_isClosedUnderIsomorphisms T.functor (triangulatedSpan Sn1)
      have := preimageProp_isTriangulated T.functor (triangulatedSpan Sn1)
      have hle : triangulatedSpan Sn ≤ preimageProp T.functor (triangulatedSpan Sn1) :=
        (triangulatedSpan_le_iff (P := Sn) (T := preimageProp T.functor (triangulatedSpan Sn1))).mpr
          fun Y ⟨s, hs, hY⟩ => by
            change triangulatedSpan Sn1 (T.functor.obj Y)
            rw [hY, ← Function.iterate_succ_apply' T.functor.obj n s]
            exact le_triangulatedSpan Sn1 _ ⟨s, hs, rfl⟩
      have hFX : triangulatedSpan Sn1 (T.functor.obj (T.inverse.obj X)) := hle _ hX
      exact (triangulatedSpan Sn1).prop_of_iso (T.counitIso.app X) hFX
    · intro hX
      have := preimageProp_isClosedUnderIsomorphisms T.inverse (triangulatedSpan Sn)
      have := preimageProp_isTriangulated T.inverse (triangulatedSpan Sn)
      have hle : triangulatedSpan Sn1 ≤ preimageProp T.inverse (triangulatedSpan Sn) :=
        (triangulatedSpan_le_iff (P := Sn1) (T := preimageProp T.inverse (triangulatedSpan Sn))).mpr
          fun Y ⟨s, hs, hY⟩ => by
            change triangulatedSpan Sn (T.inverse.obj Y)
            rw [hY, Function.iterate_succ_apply']
            exact (triangulatedSpan Sn).prop_of_iso (T.unitIso.app (Nat.iterate T.functor.obj n s))
              (le_triangulatedSpan Sn _ ⟨s, hs, rfl⟩)
      exact hle X hX

/-- If `X` is left-orthogonal to all generators of `A = triangulatedSpan S`, then `R_A(X) ≅ X`!
Used in Theorem 1.1(3) to prove `M₇ = R_ℋ(𝒮^{3ω₆}) ≅ 𝒮^{3ω₆}`. -/
theorem rightMutationObj_iso_of_extVanish_generators {S : ObjectProperty C}
    (hA : LeftAdmissibleData (triangulatedSpan S)) {X : C}
    (hOrth : ∀ s : C, S s → ExtVanish X s) :
    Nonempty (rightMutationObj hA X ≅ X) := by
  have hL : (triangulatedSpan S).leftOrthogonal X := by
    intro Y f hY
    have hV : ExtVanish X Y :=
      ((triangulatedSpan_le_iff (P := S) (T := rightOrthAllShifts X)).mpr hOrth) Y hY
    have hf0 : f ≫ (shiftFunctorZero C ℤ).inv.app Y = 0 :=
      (extVanish_iff_forall_eq_zero.mp hV) 0 _
    exact (cancel_mono ((shiftFunctorZero C ℤ).inv.app Y)).mp (by simpa using hf0)
  have hIso : IsIso (rightMutationTriangle hA X).mor₁ :=
    rightMutationObj_iso_of_leftOrthogonal hA hL
  exact ⟨@asIso _ _ _ _ (rightMutationTriangle hA X).mor₁ hIso⟩

/-- **Minimality Criterion for Lefschetz Decompositions (Proposition 3.4 of the paper):**
Given a full Lefschetz decomposition `B : Fin m → ObjectProperty C` with `m > 0` where
`B t = B 0` for `t < r` and `B t` contains every `W ∈ B 0` satisfying `ExtVanish (T^r W) W`
for `t ≥ r`, together with block-inclusion rigidity, `B` is a minimal full Lefschetz decomposition. -/
theorem isMinimalLefschetz_of_block_bound (T : C ≌ C)
    [T.functor.Additive] [T.functor.CommShift ℤ] [T.functor.IsTriangulated]
    [T.inverse.Additive] [T.inverse.CommShift ℤ] [T.inverse.IsTriangulated]
    {m : ℕ} (hm : 0 < m) (r : ℕ) (hr : 0 < r) (_hrm : r < m)
    (B : Fin m → ObjectProperty C)
    (hBfull : IsFullLefschetzDecomposition T B)
    (hBtop : ∀ t : Fin m, t.1 < r → B t = B ⟨0, hm⟩)
    (hBsmall : ∀ t : Fin m, r ≤ t.1 → ∀ W : C, B ⟨0, hm⟩ W →
      ExtVanish (Nat.iterate T.functor.obj r W) W → B t W)
    (hRigidity : ∀ D : Fin m → ObjectProperty C,
      IsFullLefschetzDecomposition T D →
      (∀ i : Fin m, (D i).IsTriangulated ∧ (D i).IsClosedUnderIsomorphisms) →
      (∀ i : Fin m, D i ≤ B i) →
      B ⟨0, hm⟩ ≤ D ⟨0, hm⟩) :
    IsMinimalLefschetzDecomposition T hm B := by
  refine ⟨hBfull, fun D hDfull hDtri hD0 => ?_⟩
  have hDle : ∀ i : Fin m, D i ≤ B i := by
    intro i W hW
    have hW0 : B ⟨0, hm⟩ W := hD0 W (hDfull.1.1 ⟨0, hm⟩ i (Nat.zero_le _) W hW)
    by_cases hir : i.1 < r
    · rw [hBtop i hir]; exact hW0
    · have hi_ge : r ≤ i.1 := by omega
      have hi_sub_lt : i.1 - r < m := by omega
      have hSub : D i ≤ D ⟨i.1 - r, hi_sub_lt⟩ :=
        hDfull.1.1 ⟨i.1 - r, hi_sub_lt⟩ i (by simp only [Fin.le_def]; omega)
      have hW_prev : D ⟨i.1 - r, hi_sub_lt⟩ W := hSub W hW
      have hlt : (⟨i.1 - r, hi_sub_lt⟩ : Fin m) < i := by simp only [Fin.lt_def]; omega
      have := (hDtri i).1
      have := (hDtri i).2
      have := (hDtri ⟨i.1 - r, hi_sub_lt⟩).1
      have := (hDtri ⟨i.1 - r, hi_sub_lt⟩).2
      have h1 : Nat.iterate (twistProp T) (i.1 - r) (D ⟨i.1 - r, hi_sub_lt⟩)
          (Nat.iterate T.functor.obj (i.1 - r) W) := by
        have hEq := iterate_twistProp_triangulatedSpan T (D ⟨i.1 - r, hi_sub_lt⟩) (i.1 - r)
          (Nat.iterate T.functor.obj (i.1 - r) W)
        have hSpan : triangulatedSpan (D ⟨i.1 - r, hi_sub_lt⟩) = D ⟨i.1 - r, hi_sub_lt⟩ :=
          le_antisymm ((triangulatedSpan_le_iff (P := D ⟨i.1 - r, hi_sub_lt⟩)
            (T := D ⟨i.1 - r, hi_sub_lt⟩)).mpr le_rfl) (le_triangulatedSpan _)
        rw [← hSpan]
        exact hEq.mpr (le_triangulatedSpan _ _ ⟨W, hW_prev, rfl⟩)
      have h2 : Nat.iterate (twistProp T) i.1 (D i)
          (Nat.iterate T.functor.obj i.1 W) := by
        have hEq := iterate_twistProp_triangulatedSpan T (D i) i.1
          (Nat.iterate T.functor.obj i.1 W)
        have hSpan : triangulatedSpan (D i) = D i :=
          le_antisymm ((triangulatedSpan_le_iff (P := D i) (T := D i)).mpr le_rfl)
            (le_triangulatedSpan _)
        rw [← hSpan]
        exact hEq.mpr (le_triangulatedSpan _ _ ⟨W, hW, rfl⟩)
      have hOrth : ExtVanish (Nat.iterate T.functor.obj i.1 W)
          (Nat.iterate T.functor.obj (i.1 - r) W) :=
        fun n => hDfull.1.2 ⟨i.1 - r, hi_sub_lt⟩ i hlt _ _ h1 h2 n
      have hEq_iter : Nat.iterate T.functor.obj i.1 W =
          Nat.iterate T.functor.obj (i.1 - r) (Nat.iterate T.functor.obj r W) := by
        rw [← Function.iterate_add_apply]
        congr 1; omega
      rw [hEq_iter] at hOrth
      have hCancel : ∀ (k : ℕ) (U V : C),
          ExtVanish (Nat.iterate T.functor.obj k U) (Nat.iterate T.functor.obj k V) →
          ExtVanish U V := by
        intro k
        induction k with
        | zero => intro U V hUV; exact hUV
        | succ k ihk =>
          intro U V hUV
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hUV
          have hInv := extVanish_of_equiv T.symm hUV
          have hStep : ExtVanish (Nat.iterate T.functor.obj k U) (Nat.iterate T.functor.obj k V) :=
            extVanish_of_iso_right (T.unitIso.app _).symm
              (extVanish_of_iso_left (T.unitIso.app _).symm hInv)
          exact ihk U V hStep
      exact hBsmall i hi_ge W hW0 (hCancel (i.1 - r) _ _ hOrth)
  exact le_antisymm hD0 (hRigidity D hDfull hDtri hDle)

/-- **Fullness via Right Orthogonal Generated by One Object (71-of-72 Fullness Transfer):**
If `U` is right-admissible, `L` is triangulated & iso-closed with `U ≤ L`, and `U^⊥ ≤ L`,
then `∀ X, L X`! Exact final step of Theorem 4.3 (`ℒ_min` fullness from `𝒞₁` fullness). -/
theorem full_of_contains_sub_and_orth_gen {U L : ObjectProperty C}
    [U.IsTriangulated] [U.IsClosedUnderIsomorphisms]
    [L.IsTriangulated] [L.IsClosedUnderIsomorphisms]
    (hU : RightAdmissibleData U)
    (hUleL : U ≤ L)
    (hOrthLeL : U.rightOrthogonal ≤ L)
    (X : C) : L X := by
  set T := leftMutationTriangle hU X
  have hT : T ∈ distTriang C := leftMutationTriangle_distinguished hU X
  have h1 : L T.obj₁ := hUleL _ (hU.rightAdj.obj X).property
  have h3 : L T.obj₃ := hOrthLeL _ (leftMutationObj_mem_rightOrthogonal hU X)
  exact prop_of_distTriang T hT h1 h3

/-! ### 4. Mutation Uniqueness, Adjunction `(5.1)`, Full-SOD Rigidity, and LES Helpers -/

/-- **Uniqueness of Left Mutation:** if `N' ⟶ X ⟶ R' ⟶ N'[1]` is ANY distinguished triangle
with `N' ∈ A` and `R' ∈ A^⊥`, then `R' ≅ leftMutationObj hA X`! -/
theorem leftMutationObj_iso_of_distTriangle {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : RightAdmissibleData A) {X : C} {T : Triangle C} (hT : T ∈ distTriang C)
    (hObj2 : T.obj₂ = X) (h1 : A T.obj₁) (h3 : A.rightOrthogonal T.obj₃) :
    Nonempty (T.obj₃ ≅ leftMutationObj hA X) := by
  subst hObj2
  set TL := leftMutationTriangle hA T.obj₂
  have hTL : TL ∈ distTriang C := leftMutationTriangle_distinguished hA T.obj₂
  have hA_TL1 : A TL.obj₁ := (hA.rightAdj.obj T.obj₂).property
  obtain ⟨α, hα, _⟩ := rightAdmissible_counit_factor hA h1 T.mor₁
  have hα' : α ≫ TL.mor₁ = T.mor₁ := hα
  have hzero : TL.mor₁ ≫ T.mor₂ = 0 := h3 _ hA_TL1
  obtain ⟨β, hβ⟩ := Triangle.coyoneda_exact₂ T hT TL.mor₁ hzero
  have hβ' : β ≫ T.mor₁ = TL.mor₁ := hβ.symm
  have hβα : β ≫ α = 𝟙 TL.obj₁ := by
    have huniq := rightAdmissible_counit_factor hA hA_TL1 TL.mor₁
    exact huniq.unique
      ((Category.assoc β α TL.mor₁).trans ((congrArg (β ≫ ·) hα').trans hβ'))
      (Category.id_comp _)
  have hαβ : α ≫ β = 𝟙 T.obj₁ := by
    have hdiff : (α ≫ β - 𝟙 T.obj₁) ≫ T.mor₁ = 0 := by
      have h1 : (α ≫ β) ≫ T.mor₁ = T.mor₁ :=
        (Category.assoc α β T.mor₁).trans ((congrArg (α ≫ ·) hβ').trans hα')
      rw [Preadditive.sub_comp, Category.id_comp, h1, sub_self]
    have hdiff1 : ((α ≫ β - 𝟙 T.obj₁)⟦(1 : ℤ)⟧') ≫ T.mor₁⟦(1 : ℤ)⟧' = 0 := by
      rw [← Functor.map_comp, hdiff, Functor.map_zero]
    obtain ⟨γ, hγ⟩ := Triangle.coyoneda_exact₁ T hT ((α ≫ β - 𝟙 T.obj₁)⟦(1 : ℤ)⟧') hdiff1
    have hγ0 : γ = 0 := h3 γ (A.le_shift 1 _ h1)
    rw [hγ0, zero_comp] at hγ
    exact sub_eq_zero.mp ((shiftFunctor C (1 : ℤ)).map_injective (by simpa using hγ))
  have hIsoα : IsIso α := ⟨⟨β, hαβ, hβα⟩⟩
  have hcomm : T.mor₁ ≫ 𝟙 T.obj₂ = α ≫ TL.mor₁ := by rw [Category.comp_id, hα']
  obtain ⟨u, hu₁, hu₂⟩ := complete_distinguished_triangle_morphism T TL hT hTL α (𝟙 T.obj₂) hcomm
  let φ : T ⟶ TL := ⟨α, 𝟙 T.obj₂, u, hcomm, hu₁, hu₂⟩
  have hIsoU : IsIso φ.hom₃ :=
    isIso₃_of_isIso₁₂ φ hT hTL (by change IsIso α; exact hIsoα)
      (by change IsIso (𝟙 T.obj₂); infer_instance)
  exact ⟨@asIso _ _ _ _ u hIsoU⟩

/-- `leftMutationObj` preserves isomorphisms: `X ≅ Y → Nonempty (L_A X ≅ L_A Y)`. -/
theorem leftMutationObj_iso_of_iso {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : RightAdmissibleData A) {X Y : C} (e : X ≅ Y) :
    Nonempty (leftMutationObj hA X ≅ leftMutationObj hA Y) := by
  let TX := leftMutationTriangle hA X
  have hTX : TX ∈ distTriang C := leftMutationTriangle_distinguished hA X
  let T' : Triangle C := Triangle.mk (TX.mor₁ ≫ e.hom) (e.inv ≫ TX.mor₂) TX.mor₃
  have hIsoT : TX ≅ T' :=
    Triangle.isoMk TX T' (Iso.refl _) e (Iso.refl _)
      (by dsimp [T', TX, leftMutationTriangle]; rw [Category.id_comp])
      (by dsimp [T', TX, leftMutationTriangle]; rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.comp_id])
      (by dsimp [T', TX, leftMutationTriangle]; rw [Category.id_comp, (shiftFunctor C (1 : ℤ)).map_id, Category.comp_id])
  have hT' : T' ∈ distTriang C := isomorphic_distinguished TX hTX T' hIsoT.symm
  exact leftMutationObj_iso_of_distTriangle hA (T := T') (X := Y) hT' rfl (hA.rightAdj.obj X).property
    (leftMutationObj_mem_rightOrthogonal hA X)

/-- **Adjunction `(5.1)` of the paper:** for any right-admissible subcategory `A`,
any `M : C`, and any `R ∈ A^⊥`, precomposition with `M ⟶ L_A(M)` is a `k`-linear isomorphism
`(leftMutationObj hA M ⟶ R) ≃ₗ[k] (M ⟶ R)` (automatically natural in `R`!). -/
def leftMutationObj_homEquiv (k : Type*) [Field k] [Linear k C]
    {A : ObjectProperty C} [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : RightAdmissibleData A) (M : C) {R : C} (hR : A.rightOrthogonal R) :
    (leftMutationObj hA M ⟶ R) ≃ₗ[k] (M ⟶ R) := by
  set TL := leftMutationTriangle hA M
  have hTL : TL ∈ distTriang C := leftMutationTriangle_distinguished hA M
  have hA1 : A TL.obj₁ := (hA.rightAdj.obj M).property
  let toLin : (TL.obj₃ ⟶ R) →ₗ[k] (M ⟶ R) :=
    { toFun := fun f => TL.mor₂ ≫ f
      map_add' := fun f g => Preadditive.comp_add _ _ _ _ _ _
      map_smul' := fun c f => Linear.comp_smul _ _ _ _ c f }
  refine LinearEquiv.ofBijective toLin ⟨?_, ?_⟩
  · intro f g hfg
    apply sub_eq_zero.mp
    have hdiff : TL.mor₂ ≫ (f - g) = 0 := by
      rw [Preadditive.comp_sub]; exact sub_eq_zero.mpr hfg
    obtain ⟨u, hu⟩ := Triangle.yoneda_exact₃ TL hTL (f - g) hdiff
    have hu0 : u = 0 := hR u (A.le_shift 1 _ hA1)
    rw [hu, hu0, comp_zero]
  · intro g
    have hg0 : TL.mor₁ ≫ g = 0 := hR (TL.mor₁ ≫ g) hA1
    obtain ⟨f, hf⟩ := Triangle.yoneda_exact₂ TL hTL g hg0
    exact ⟨f, hf.symm⟩

/-- **Full-SOD Left/Right Block Characterization (`ℬ^⊥ ≤ 𝒜` and `^⊥ 𝒜 ≤ ℬ`):**
If `⟨𝒜, ℬ⟩` is a full semiorthogonal decomposition (`Ext^•(ℬ, 𝒜) = 0`, `triangulatedSpan (𝒜 ∨ ℬ) = ⊤`)
with `𝒜` and `ℬ` right-admissible, then `ℬ^⊥ ≤ 𝒜` and `^⊥ 𝒜 ≤ ℬ`! -/
theorem rightOrth_eq_leftBlock_of_sod {A B : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    [B.IsTriangulated] [B.IsClosedUnderIsomorphisms]
    (hA : RightAdmissibleData A)
    (hOrth : ∀ X Y : C, A X → B Y → ExtVanish Y X)
    (hFull : ∀ X : C, triangulatedSpan (fun Y => A Y ∨ B Y) X) :
    B.rightOrthogonal ≤ A := by
  have hAle : A ≤ B.rightOrthogonal := by
    intro X hX Y f hY
    have hV : ExtVanish Y X := hOrth X Y hX hY
    have hf0 : f ≫ (shiftFunctorZero C ℤ).inv.app X = 0 :=
      (extVanish_iff_forall_eq_zero.mp hV) 0 _
    exact (cancel_mono ((shiftFunctorZero C ℤ).inv.app X)).mp (by simpa using hf0)
  intro Y hY
  set TL := leftMutationTriangle hA Y
  have hTL : TL ∈ distTriang C := leftMutationTriangle_distinguished hA Y
  have hA1 : A TL.obj₁ := (hA.rightAdj.obj Y).property
  have hB3 : B.rightOrthogonal TL.obj₃ := by
    have hrot := rot_of_distTriang TL hTL
    exact prop_of_distTriang TL.rotate hrot hY
      (B.rightOrthogonal.le_shift 1 _ (hAle _ hA1))
  have hA3 : A.rightOrthogonal TL.obj₃ := leftMutationObj_mem_rightOrthogonal hA Y
  have hAllOrth : ∀ Z : C, (fun W => ∀ f : W ⟶ TL.obj₃, f = 0) Z := by
    let Q : ObjectProperty C := fun W => ExtVanish W TL.obj₃
    have hAB : (fun W => A W ∨ B W) ≤ Q := by
      rintro W (hAW | hBW) n
      · refine subsingleton_of_forall_eq 0 fun f => ?_
        have hS : A (W⟦(-n)⟧) := A.le_shift (-n) W hAW
        let g : W⟦(-n)⟧ ⟶ TL.obj₃ :=
          (shiftFunctor C (-n)).map f ≫ (shiftFunctorCompIsoId C n (-n) (by omega)).hom.app TL.obj₃
        have hg : g = 0 := hA3 g hS
        have h1 : (shiftFunctor C (-n)).map f = 0 :=
          (cancel_mono ((shiftFunctorCompIsoId C n (-n) (by omega)).hom.app TL.obj₃)).mp (by simpa [g] using hg)
        exact (shiftFunctor C (-n)).map_injective (by simpa using h1)
      · refine subsingleton_of_forall_eq 0 fun f => ?_
        have hS : B (W⟦(-n)⟧) := B.le_shift (-n) W hBW
        let g : W⟦(-n)⟧ ⟶ TL.obj₃ :=
          (shiftFunctor C (-n)).map f ≫ (shiftFunctorCompIsoId C n (-n) (by omega)).hom.app TL.obj₃
        have hg : g = 0 := hB3 g hS
        have h1 : (shiftFunctor C (-n)).map f = 0 :=
          (cancel_mono ((shiftFunctorCompIsoId C n (-n) (by omega)).hom.app TL.obj₃)).mp (by simpa [g] using hg)
        exact (shiftFunctor C (-n)).map_injective (by simpa using h1)
    intro Z f
    have hQ : Q Z := ((triangulatedSpan_le_iff (T := leftOrthAllShifts TL.obj₃)).mpr hAB) Z (hFull Z)
    have hf0 : f ≫ (shiftFunctorZero C ℤ).inv.app TL.obj₃ = 0 :=
      (extVanish_iff_forall_eq_zero.mp hQ) 0 _
    exact (cancel_mono ((shiftFunctorZero C ℤ).inv.app TL.obj₃)).mp (by simpa using hf0)
  have hZero3 : IsZero TL.obj₃ := by
    rw [IsZero.iff_id_eq_zero]; exact hAllOrth TL.obj₃ (𝟙 TL.obj₃)
  have hIso1 : IsIso TL.mor₁ := (TL.isZero₃_iff_isIso₁ hTL).mp hZero3
  exact A.prop_of_iso (@asIso _ _ _ _ TL.mor₁ hIso1) hA1

/-- Dual companion: under the same hypotheses plus `hB : RightAdmissibleData B`, `^⊥ 𝒜 ≤ ℬ`! -/
theorem leftOrth_eq_rightBlock_of_sod {A B : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    [B.IsTriangulated] [B.IsClosedUnderIsomorphisms]
    (hA : RightAdmissibleData A) (hB : RightAdmissibleData B)
    (hOrth : ∀ X Y : C, A X → B Y → ExtVanish Y X)
    (hFull : ∀ X : C, triangulatedSpan (fun Y => A Y ∨ B Y) X) :
    A.leftOrthogonal ≤ B := by
  have hBorthLeA := rightOrth_eq_leftBlock_of_sod hA hOrth hFull
  intro Z hZ
  set TL := leftMutationTriangle hB Z
  have hTL : TL ∈ distTriang C := leftMutationTriangle_distinguished hB Z
  have hA3 : A TL.obj₃ := hBorthLeA _ (leftMutationObj_mem_rightOrthogonal hB Z)
  have hmor2_zero : TL.mor₂ = 0 := hZ TL.mor₂ hA3
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₂ TL hTL (𝟙 TL.obj₂) (by rw [Category.id_comp, hmor2_zero])
  exact mem_of_retract_of_rightAdmissible hB s TL.mor₁ hs.symm (hB.rightAdj.obj Z).property

/-- **PROVED General Full-Lefschetz Block-Inclusion Rigidity:**
For ANY two full Lefschetz decompositions `D` and `B` of length `m > 0` with `D i ≤ B i` for all `i`,
if `D 0` is right-admissible, then `B 0 ≤ D 0` (hence `D 0 = B 0`)! -/
theorem full_lefschetz_block_rigidity (T : C ≌ C)
    [T.inverse.Additive] [T.inverse.CommShift ℤ] [T.inverse.IsTriangulated]
    {m : ℕ} (hm : 0 < m)
    (B D : Fin m → ObjectProperty C)
    [(D ⟨0, hm⟩).IsTriangulated] [(D ⟨0, hm⟩).IsClosedUnderIsomorphisms]
    (hB : IsLefschetzDecomposition T B)
    (hD : IsFullLefschetzDecomposition T D)
    (hD0_adm : RightAdmissibleData (D ⟨0, hm⟩))
    (hDleB : ∀ i : Fin m, D i ≤ B i) :
    B ⟨0, hm⟩ ≤ D ⟨0, hm⟩ := by
  set U_tail : ObjectProperty C :=
    triangulatedSpan (fun Y => ∃ j : Fin m, 0 < j.1 ∧ Nat.iterate (twistProp T) j.1 (D j) Y)
  have hOrth : ∀ X Y : C, D ⟨0, hm⟩ X → U_tail Y → ExtVanish Y X := by
    intro X Y hX hY
    refine ((triangulatedSpan_le_iff (T := leftOrthAllShifts X)).mpr ?_) Y hY
    rintro W ⟨j, hjpos, hWj⟩
    exact hD.1.2 ⟨0, hm⟩ j hjpos X W hX hWj
  have hFull : ∀ X : C, triangulatedSpan (fun Y => D ⟨0, hm⟩ Y ∨ U_tail Y) X := by
    intro X
    have hSub : (fun Y => ∃ i : Fin m, Nat.iterate (twistProp T) i.1 (D i) Y) ≤
        triangulatedSpan (fun Y => D ⟨0, hm⟩ Y ∨ U_tail Y) := by
      rintro Y ⟨i, hYi⟩
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · have hiEq : i = ⟨0, hm⟩ := Fin.ext hi0
        subst hiEq
        exact le_triangulatedSpan _ Y (Or.inl hYi)
      · exact le_triangulatedSpan _ Y (Or.inr (le_triangulatedSpan _ Y ⟨i, hipos, hYi⟩))
    exact ((triangulatedSpan_le_iff (T := triangulatedSpan _)).mpr hSub) X (hD.2 X)
  have hLe := rightOrth_eq_leftBlock_of_sod hD0_adm hOrth hFull
  intro W hW
  apply hLe W
  intro Y f hY
  have hV : ExtVanish Y W := by
    refine ((triangulatedSpan_le_iff (T := leftOrthAllShifts W)).mpr ?_) Y hY
    rintro Z ⟨j, hjpos, hZj⟩
    have hZjB : Nat.iterate (twistProp T) j.1 (B j) Z := by
      have hmono : ∀ (n : ℕ) {P Q : ObjectProperty C}, P ≤ Q →
          Nat.iterate (twistProp T) n P ≤ Nat.iterate (twistProp T) n Q := by
        intro n; induction n with
        | zero => intro P Q h; exact h
        | succ n ihn =>
          intro P Q h X hX
          rw [Function.iterate_succ_apply'] at hX ⊢
          exact ihn h _ hX
      exact hmono j.1 (hDleB j) Z hZj
    exact hB.2 ⟨0, hm⟩ j hjpos W Z hW hZjB
  have hf0 : f ≫ (shiftFunctorZero C ℤ).inv.app W = 0 :=
    (extVanish_iff_forall_eq_zero.mp hV) 0 _
  exact (cancel_mono ((shiftFunctorZero C ℤ).inv.app W)).mp (by simpa using hf0)

/-- Retract invariance of `ExtVanish (Φ X) X`: if `U` is a retract of `Y` (`s ≫ r = 𝟙 U`),
then `ExtVanish (Φ Y) Y → ExtVanish (Φ U) U`. -/
lemma extVanish_of_retract_equiv (Φ : C ⥤ C) [Φ.Additive] [Φ.CommShift ℤ]
    {U Y : C} (s : U ⟶ Y) (r : Y ⟶ U) (hsr : s ≫ r = 𝟙 U)
    (hY : ExtVanish (Φ.obj Y) Y) : ExtVanish (Φ.obj U) U :=
  extVanish_iff_forall_eq_zero.mpr fun n f => by
    have h0 : Φ.map r ≫ f ≫ s⟦n⟧' = 0 := (extVanish_iff_forall_eq_zero.mp hY) n (Φ.map r ≫ f ≫ s⟦n⟧')
    have h1 : (Φ.map s ≫ Φ.map r) ≫ f ≫ (s⟦n⟧' ≫ r⟦n⟧') = 0 := by
      have h' : Φ.map s ≫ (Φ.map r ≫ f ≫ s⟦n⟧') ≫ r⟦n⟧' = 0 := by rw [h0, zero_comp, comp_zero]
      simpa only [Category.assoc] using h'
    rw [← Φ.map_comp, hsr, Φ.map_id, Category.id_comp, ← Functor.map_comp, hsr,
      (shiftFunctor C n).map_id, Category.comp_id] at h1
    exact h1

/-- **Pure-LES `Ext` Isomorphism (Right, `Ext^•(W, A) = 0`):**
In a distinguished triangle `A → B → C → A[1]`, if `Ext^•(W, A) = 0`, then postcomposition
with `B → C` is a `k`-linear isomorphism `(W ⟶ B⟦p⟧) ≃ₗ[k] (W ⟶ C⟦p⟧)`! -/
def extIsoRight_of_first_zero (k : Type*) [Field k] [Linear k C]
    {W : C} {T : Triangle C} (hT : T ∈ distTriang C)
    (h1 : ExtVanish W T.obj₁) (p : ℤ) :
    (W ⟶ T.obj₂⟦p⟧) ≃ₗ[k] (W ⟶ T.obj₃⟦p⟧) := by
  have hTp := Triangle.shift_distinguished T hT p
  let toLin : (W ⟶ T.obj₂⟦p⟧) →ₗ[k] (W ⟶ T.obj₃⟦p⟧) :=
    { toFun := fun f => f ≫ ((Triangle.shiftFunctor C p).obj T).mor₂
      map_add' := fun f g => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun c f => Linear.smul_comp _ _ _ c f _ }
  refine LinearEquiv.ofBijective toLin ⟨?_, ?_⟩
  · intro f g hfg
    apply sub_eq_zero.mp
    have hdiff : (f - g) ≫ ((Triangle.shiftFunctor C p).obj T).mor₂ = 0 := by
      rw [Preadditive.sub_comp]; exact sub_eq_zero.mpr hfg
    obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ hTp (f - g) hdiff
    have hu0 : u = 0 := (extVanish_iff_forall_eq_zero.mp h1) p u
    rw [hu, hu0, zero_comp]
  · intro y
    have hy0 : y ≫ ((Triangle.shiftFunctor C p).obj T).mor₃ = 0 := by
      have h0 : (y ≫ ((Triangle.shiftFunctor C p).obj T).mor₃) ≫
          (shiftFunctorAdd C p 1).inv.app T.obj₁ = 0 :=
        (extVanish_iff_forall_eq_zero.mp h1) (p + 1) _
      exact (cancel_mono ((shiftFunctorAdd C p 1).inv.app T.obj₁)).mp (by simpa using h0)
    obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₃ _ hTp y hy0
    exact ⟨f, hf.symm⟩

/-- **Pure-LES `Ext` Isomorphism (Right, `Ext^•(W, C) = 0`):**
In a distinguished triangle `A → B → C → A[1]`, if `Ext^•(W, C) = 0`, then postcomposition
with `A → B` is a `k`-linear isomorphism `(W ⟶ A⟦p⟧) ≃ₗ[k] (W ⟶ B⟦p⟧)`! -/
def extIsoRight_of_third_zero (k : Type*) [Field k] [Linear k C]
    {W : C} {T : Triangle C} (hT : T ∈ distTriang C)
    (h3 : ExtVanish W T.obj₃) (p : ℤ) :
    (W ⟶ T.obj₁⟦p⟧) ≃ₗ[k] (W ⟶ T.obj₂⟦p⟧) := by
  have hinv := inv_rot_of_distTriang T hT
  exact extIsoRight_of_first_zero k hinv (extVanish_shift_right (-1) h3) p

/-- **Pure-LES `Ext` Isomorphism (Left, `Ext^•(A, W) = 0`):**
In a distinguished triangle `A → B → C → A[1]`, if `Ext^•(A, W) = 0`, then precomposition
with `B → C` is a `k`-linear isomorphism `(C ⟶ W⟦p⟧) ≃ₗ[k] (B ⟶ W⟦p⟧)`! -/
def extIsoLeft_of_first_zero (k : Type*) [Field k] [Linear k C]
    {W : C} {T : Triangle C} (hT : T ∈ distTriang C)
    (h1 : ExtVanish T.obj₁ W) (p : ℤ) :
    (T.obj₃ ⟶ W⟦p⟧) ≃ₗ[k] (T.obj₂ ⟶ W⟦p⟧) := by
  let toLin : (T.obj₃ ⟶ W⟦p⟧) →ₗ[k] (T.obj₂ ⟶ W⟦p⟧) :=
    { toFun := fun f => T.mor₂ ≫ f
      map_add' := fun f g => Preadditive.comp_add _ _ _ _ _ _
      map_smul' := fun c f => Linear.comp_smul _ _ _ _ c f }
  refine LinearEquiv.ofBijective toLin ⟨?_, ?_⟩
  · intro f g hfg
    apply sub_eq_zero.mp
    have hdiff : T.mor₂ ≫ (f - g) = 0 := by
      rw [Preadditive.comp_sub]; exact sub_eq_zero.mpr hfg
    obtain ⟨u, hu⟩ := Triangle.yoneda_exact₃ T hT (f - g) hdiff
    have hu0 : u = 0 := (extVanish_iff_forall_eq_zero.mp (extVanish_shift_left 1 h1)) p u
    rw [hu, hu0, comp_zero]
  · intro g
    have hg0 : T.mor₁ ≫ g = 0 := (extVanish_iff_forall_eq_zero.mp h1) p (T.mor₁ ≫ g)
    obtain ⟨f, hf⟩ := Triangle.yoneda_exact₂ T hT g hg0
    exact ⟨f, hf.symm⟩

/-- **Pure-LES `Ext` Isomorphism (Left, `Ext^•(C, W) = 0`):**
In a distinguished triangle `A → B → C → A[1]`, if `Ext^•(C, W) = 0`, then precomposition
with `A → B` is a `k`-linear isomorphism `(B ⟶ W⟦p⟧) ≃ₗ[k] (A ⟶ W⟦p⟧)`! -/
def extIsoLeft_of_third_zero (k : Type*) [Field k] [Linear k C]
    {W : C} {T : Triangle C} (hT : T ∈ distTriang C)
    (h3 : ExtVanish T.obj₃ W) (p : ℤ) :
    (T.obj₂ ⟶ W⟦p⟧) ≃ₗ[k] (T.obj₁ ⟶ W⟦p⟧) :=
  extIsoLeft_of_first_zero k (inv_rot_of_distTriang T hT) (extVanish_shift_left (-1) h3) p

/-- **Pure-LES `Ext` Shift Isomorphism (Left, `Ext^•(B, W) = 0`):**
In a distinguished triangle `A → B → C → A[1]`, if `Ext^•(B, W) = 0`, then precomposition
with `C → A[1]` gives a `k`-linear isomorphism `(A⟦1⟧ ⟶ W⟦p⟧) ≃ₗ[k] (C ⟶ W⟦p⟧)`! -/
def extIsoLeft_of_mid_zero (k : Type*) [Field k] [Linear k C]
    {W : C} {T : Triangle C} (hT : T ∈ distTriang C)
    (h2 : ExtVanish T.obj₂ W) (p : ℤ) :
    (T.obj₁⟦(1 : ℤ)⟧ ⟶ W⟦p⟧) ≃ₗ[k] (T.obj₃ ⟶ W⟦p⟧) :=
  extIsoLeft_of_first_zero k (rot_of_distTriang T hT) h2 p

/-- **Pure-LES Non-Vanishing for the `D^b(A₂)` Cone Indecomposable (Prop 3.4):**
If `A → B → C → A[1]` is a distinguished triangle, `Φ` is an exact endofunctor, and
`Ext^•(Φ A, A) = k[-6]`, `Ext^•(Φ A, B) = k[-6]`, `Ext^•(Φ B, A) = 0`, `Ext^•(Φ B, B) = k[-6]`,
then `¬ ExtVanish (Φ C) C`! (Proved purely by finite-dimensional linear algebra on the LES!) -/
theorem not_extVanish_cone_of_gram (k : Type*) [Field k] [Linear k C]
    (Φ : C ⥤ C) [Φ.Additive] [Φ.CommShift ℤ] [Φ.IsTriangulated]
    {T : Triangle C} (hT : T ∈ distTriang C)
    (hAA6 : Nonempty ((Φ.obj T.obj₁ ⟶ T.obj₁⟦(6 : ℤ)⟧) ≃ₗ[k] k))
    (hAA_other : ∀ p : ℤ, p ≠ 6 → Subsingleton (Φ.obj T.obj₁ ⟶ T.obj₁⟦p⟧))
    (hAB6 : Nonempty ((Φ.obj T.obj₁ ⟶ T.obj₂⟦(6 : ℤ)⟧) ≃ₗ[k] k))
    (_hAB_other : ∀ p : ℤ, p ≠ 6 → Subsingleton (Φ.obj T.obj₁ ⟶ T.obj₂⟦p⟧))
    (hBA : ExtVanish (Φ.obj T.obj₂) T.obj₁)
    (hBB6 : ∃ y0 : Φ.obj T.obj₂ ⟶ T.obj₂⟦(6 : ℤ)⟧, y0 ≠ 0)
    (hBB_other : ∀ p : ℤ, p ≠ 6 → Subsingleton (Φ.obj T.obj₂ ⟶ T.obj₂⟦p⟧)) :
    ¬ ExtVanish (Φ.obj T.obj₃) T.obj₃ := by
  intro hCC
  -- Step 1: From `Ext^•(Φ B, A) = 0`, `Ext^p(Φ B, C) ≃ Ext^p(Φ B, B)` for all `p`!
  have hBC6 : ∃ z0 : Φ.obj T.obj₂ ⟶ T.obj₃⟦(6 : ℤ)⟧, z0 ≠ 0 := by
    rcases hBB6 with ⟨y0, hy0⟩
    refine ⟨(extIsoRight_of_first_zero k hT hBA 6) y0, fun h0 => hy0 ?_⟩
    exact (extIsoRight_of_first_zero k hT hBA 6).injective (h0.trans (map_zero _).symm)
  have hBC_other : ∀ p : ℤ, p ≠ 6 → Subsingleton (Φ.obj T.obj₂ ⟶ T.obj₃⟦p⟧) := fun p hp =>
    (extIsoRight_of_first_zero k hT hBA p).symm.toEquiv.subsingleton_congr.mpr (hBB_other p hp)
  -- Step 2: Apply `Hom(-, C)` to the distinguished triangle `Φ A → Φ B → Φ C → (Φ A)[1]`!
  -- Since `Ext^•(Φ C, C) = 0`, `Ext^p(Φ B, C) ≃ Ext^p(Φ A, C)` for ALL `p`!
  have hΦT : Φ.mapTriangle.obj T ∈ distTriang C := Φ.map_distinguished T hT
  have hAC6 : ∃ z : Φ.obj T.obj₁ ⟶ T.obj₃⟦(6 : ℤ)⟧, z ≠ 0 := by
    rcases hBC6 with ⟨z0, hz0⟩
    refine ⟨(extIsoLeft_of_third_zero k hΦT hCC 6) z0, fun h0 => hz0 ?_⟩
    exact (extIsoLeft_of_third_zero k hΦT hCC 6).injective (h0.trans (map_zero _).symm)
  have hAC5 : Subsingleton (Φ.obj T.obj₁ ⟶ T.obj₃⟦(5 : ℤ)⟧) :=
    (extIsoLeft_of_third_zero k hΦT hCC 5).toEquiv.subsingleton_congr.mp (hBC_other 5 (by omega))
  -- Step 3: Look at the LES of `Hom(Φ A, -)` on `A → B → C → A[1]` around degree 5 and 6:
  have hT6 := Triangle.shift_distinguished T hT 6
  let f1 : (Φ.obj T.obj₁ ⟶ T.obj₁⟦(6 : ℤ)⟧) →ₗ[k] (Φ.obj T.obj₁ ⟶ T.obj₂⟦(6 : ℤ)⟧) :=
    { toFun := fun g => g ≫ ((Triangle.shiftFunctor C (6 : ℤ)).obj T).mor₁
      map_add' := fun g₁ g₂ => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun c g => Linear.smul_comp _ _ _ c g _ }
  have hf1_inj : Function.Injective f1 := by
    intro g₁ g₂ hEq
    apply sub_eq_zero.mp
    have hzero : (g₁ - g₂) ≫ ((Triangle.shiftFunctor C (6 : ℤ)).obj T).mor₁ = 0 := by
      rw [Preadditive.sub_comp]; exact sub_eq_zero.mpr hEq
    have hinv := inv_rot_of_distTriang _ hT6
    obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ hinv (g₁ - g₂) hzero
    have hu0 : u = 0 := by
      let u' : Φ.obj T.obj₁ ⟶ T.obj₃⟦(5 : ℤ)⟧ :=
        u ≫ (shiftFunctorAdd' C 6 (-1) 5 (by omega)).inv.app T.obj₃
      have h0 : u' = 0 := @Subsingleton.elim _ hAC5 u' 0
      exact (cancel_mono ((shiftFunctorAdd' C 6 (-1) 5 (by omega)).inv.app T.obj₃)).mp (by simpa [u'] using h0)
    rw [hu, hu0, zero_comp]
  rcases hAA6 with ⟨eAA⟩
  rcases hAB6 with ⟨eAB⟩
  have hf1_surj : Function.Surjective f1 := by
    let φ : k →ₗ[k] k := eAB.toLinearMap.comp (f1.comp eAA.symm.toLinearMap)
    have hφ_inj : Function.Injective φ := eAB.injective.comp (hf1_inj.comp eAA.symm.injective)
    have hφ1 : φ 1 ≠ 0 := fun h => one_ne_zero (hφ_inj (h.trans (map_zero φ).symm))
    intro y
    refine ⟨eAA.symm ((eAB y) * (φ 1)⁻¹), ?_⟩
    apply eAB.injective
    have hmul : φ ((eAB y) * (φ 1)⁻¹) = eAB y := by
      have hsm : ((eAB y) * (φ 1)⁻¹) • (1 : k) = (eAB y) * (φ 1)⁻¹ := smul_eq_mul _ _ |>.trans (mul_one _)
      rw [← hsm, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hφ1, mul_one]
    exact hmul
  rcases hAC6 with ⟨z, hz_ne⟩
  have hz3 : z ≫ ((Triangle.shiftFunctor C (6 : ℤ)).obj T).mor₃ = 0 := by
    have h0 : (z ≫ ((Triangle.shiftFunctor C (6 : ℤ)).obj T).mor₃) ≫
        (shiftFunctorAdd C 6 1).inv.app T.obj₁ = 0 :=
      @Subsingleton.elim _ (hAA_other 7 (by omega)) _ 0
    exact (cancel_mono ((shiftFunctorAdd C 6 1).inv.app T.obj₁)).mp (by simpa using h0)
  obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₃ _ hT6 z hz3
  obtain ⟨x, hx⟩ := hf1_surj y
  have hz0 : z = 0 := by
    rw [hy, ← hx]
    have hc := comp_distTriang_mor_zero₁₂ ((Triangle.shiftFunctor C (6 : ℤ)).obj T) hT6
    exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) hc).trans comp_zero)
  exact hz_ne hz0

end E6Adjoint.TriangulatedCalculus
