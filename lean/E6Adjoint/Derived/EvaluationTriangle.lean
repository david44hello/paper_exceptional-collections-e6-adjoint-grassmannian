-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import E6Adjoint.Foundations.TriangulatedCalculus
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Evaluation at a single exceptional object (Proposition 5.4)

The components of the evaluation map are a basis of `Hom(A, B)`. Applying
`Hom(A, -)` gives an isomorphism, so the cone is right orthogonal to `A`.
-/

open CategoryTheory CategoryTheory.Limits Pretriangulated
open E6Adjoint.Triangulated

namespace E6Adjoint.TriangulatedCalculus

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- If the first arrow induces an isomorphism in degree zero and both source
and target have no other Ext from `A`, its cone is right orthogonal to `A`. -/
theorem extVanish_cone_of_bijective {A : C} {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : ∀ p : ℤ, p ≠ 0 → Subsingleton (A ⟶ T.obj₁⟦p⟧))
    (h₂ : ∀ p : ℤ, p ≠ 0 → Subsingleton (A ⟶ T.obj₂⟦p⟧))
    (hf : Function.Bijective (fun v : A ⟶ T.obj₁ => v ≫ T.mor₁)) :
    ExtVanish A T.obj₃ := by
  -- Two inverse rotations put the first arrow in the connecting position.
  apply extVanish_of_iso_right (shiftNegShift T.obj₃ (1 : ℤ))
  apply extVanish_shift_right
  refine extVanish_right_of_connecting_bijective
    (inv_rot_of_distTriang _ (inv_rot_of_distTriang T hT)) ?_ h₁ ?_
  · intro p hp
    exact ((shiftFunctorAdd C (-1 : ℤ) p).app T.obj₂).homToEquiv.subsingleton_congr.mp
      (h₂ (-1 + p) (by omega))
  · let e := (shiftNegShift T.obj₂ (1 : ℤ)).symm
    change Function.Bijective (fun v : A ⟶ T.obj₁ => v ≫ T.mor₁ ≫ e.hom)
    simp only [← Category.assoc]
    exact (e.homToEquiv (Z := A)).bijective.comp hf

/-- Shift the source to test vanishing componentwise in a finite biproduct. -/
lemma subsingleton_hom_shift_biproduct {X A : C} {p : ℤ}
    (h : Subsingleton (X ⟶ A⟦p⟧)) (n : ℕ) :
    Subsingleton (X ⟶ (⨁ fun _ : Fin n => A)⟦p⟧) := by
  let adj := (shiftEquiv C p).symm.toAdjunction
  have h' := (adj.homEquiv X A).subsingleton_congr.mpr h
  apply (adj.homEquiv X (⨁ fun _ : Fin n => A)).subsingleton_congr.mp
  exact ⟨fun u v => biproduct.hom_ext u v fun _ => h'.elim _ _⟩

variable (k : Type*) [Field k] [Linear k C]

/-- Projecting to each copy of `A` identifies maps into the biproduct with
tuples of maps into `A`. -/
lemma finite_finrank_hom_biproduct (X A : C) (n : ℕ) (h : Module.Finite k (X ⟶ A)) :
    Module.Finite k (X ⟶ ⨁ fun _ : Fin n => A) ∧
    Module.finrank k (X ⟶ ⨁ fun _ : Fin n => A) = n * Module.finrank k (X ⟶ A) := by
  let F := fun _ : Fin n => A
  let e : (X ⟶ ⨁ F) ≃ₗ[k] (Fin n → (X ⟶ A)) :=
    { toFun := fun u i => u ≫ biproduct.π F i
      map_add' := fun u v => funext fun i => Preadditive.add_comp _ _ _ u v _
      map_smul' := fun c u => funext fun i => Linear.smul_comp _ _ _ c u _
      invFun := fun v => biproduct.lift (f := F) v
      left_inv := fun u => biproduct.hom_ext _ _ fun i => biproduct.lift_π _ i
      right_inv := fun v => funext fun i => biproduct.lift_π _ i }
  refine ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans ?_⟩
  rw [Module.finrank_pi_fintype k (M := fun _ : Fin n => X ⟶ A)]
  simp

/-- Evaluation on the copies of an exceptional object induces a bijection
on maps out of that object. Surjectivity follows by expanding in the basis,
and exceptionality makes the two dimensions equal. -/
lemma bijective_postcomp_evaluation {A B : C} {n : ℕ} (hA : IsExceptional k A)
    (b : Module.Basis (Fin n) k (A ⟶ B)) :
    Function.Bijective (fun v : A ⟶ ⨁ fun _ : Fin n => A =>
      v ≫ biproduct.desc (f := fun _ : Fin n => A) b) := by
  let F := fun _ : Fin n => A
  let f := biproduct.desc (f := F) b
  have hsurj : Function.Surjective (Linear.rightComp k A f) := by
    intro u
    refine ⟨∑ i, b.repr u i • biproduct.ι F i, ?_⟩
    simp only [Linear.rightComp_apply, Preadditive.sum_comp, Linear.smul_comp,
      f, biproduct.ι_desc, b.sum_repr]
  obtain ⟨e⟩ := hA.1
  obtain ⟨hfin, hrank⟩ := finite_finrank_hom_biproduct k A A n (Module.Finite.equiv e.symm)
  have := Module.Finite.of_basis b
  have heq : Module.finrank k (A ⟶ ⨁ F) = Module.finrank k (A ⟶ B) := by
    rw [hrank, e.finrank_eq, Module.finrank_self, mul_one, Module.finrank_eq_card_basis b,
      Fintype.card_fin]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := Linear.rightComp k A f) heq).mpr hsurj, hsurj⟩

/-- The single-object evaluation triangle used in Proposition 5.4.
The two rank-27 Hom spaces determine the rank of `Hom(E, W)` independently
of the composition map to `Hom(E, B)`. -/
theorem exists_evaluation_triangle (E A B : C) (hA : IsExceptional k A)
    (hAB : Module.Finite k (A ⟶ B)) (hEA : Module.Finite k (E ⟶ A))
    (dAB : Module.finrank k (A ⟶ B) = 27) (dEA : Module.finrank k (E ⟶ A) = 27)
    (extAB : ∀ p : ℤ, p ≠ 0 → Subsingleton (A ⟶ B⟦p⟧))
    (extEA : ∀ p : ℤ, p ≠ 0 → Subsingleton (E ⟶ A⟦p⟧)) :
    ∃ (W K : C) (f : W ⟶ B) (g : B ⟶ K) (h : K ⟶ W⟦1⟧),
      Triangle.mk f g h ∈ distTriang C ∧
      triangulatedSpan (fun Y => Y = A) W ∧
      ExtVanish A K ∧
      (∀ p : ℤ, p ≠ 0 → Subsingleton (E ⟶ W⟦p⟧)) ∧
      Module.Finite k (E ⟶ W) ∧ Module.finrank k (E ⟶ W) = 729 ∧
      (∀ u : A ⟶ B, ∃ v : A ⟶ W, v ≫ f = u) := by
  let F := fun _ : Fin 27 => A
  let b := Module.finBasisOfFinrankEq k (A ⟶ B) dAB
  let f := biproduct.desc (f := F) b
  have hf := bijective_postcomp_evaluation k hA b
  obtain ⟨K, g, h, hT⟩ := distinguished_cocone_triangle f
  obtain ⟨hfin, hrank⟩ := finite_finrank_hom_biproduct k E A 27 hEA
  refine ⟨⨁ F, K, f, g, h, hT, ?_, ?_, ?_, hfin, ?_, hf.2⟩
  · exact (triangulatedSpan (fun Y => Y = A)).prop_of_isLimit_fan
      (biproduct.isLimit F) (fun _ => le_triangulatedSpan _ _ rfl)
  · exact extVanish_cone_of_bijective hT
      (fun p hp => subsingleton_hom_shift_biproduct (hA.2 p hp) 27) extAB hf
  · exact fun p hp => subsingleton_hom_shift_biproduct (extEA p hp) 27
  · rw [hrank, dEA]

end E6Adjoint.TriangulatedCalculus
