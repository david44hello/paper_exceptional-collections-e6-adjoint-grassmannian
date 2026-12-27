-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import E6Adjoint.Derived.ComplexFiltration
public import E6Adjoint.Derived.ReflectFiltration

@[expose] public section

/-!
# The seven terms of the Koszul resolution

Apply the truncation filtration to the resolution before tensoring. Its six
positive exterior powers have no cohomology. The last remaining quotient
comes from the structure sheaf.
-/

open CategoryTheory CategoryTheory.Limits Pretriangulated
open E6Adjoint.TriangulatedCalculus E6Adjoint.Derived.ComplexFiltration

namespace E6Adjoint.SliceResolution

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

/-- Termwise description of the resolution on a smooth codimension-six slice. -/
def Resolved (F : C ⥤ DerivedCategory A) (Λ : Fin 7 → C) (Z : C) : Prop :=
  ∃ K : CochainComplex A ℤ,
    (∀ j, j < -6 ∨ 0 < j → IsZero (K.X j)) ∧
    (∀ j : Fin 7, Nonempty ((DerivedCategory.singleFunctor A 0).obj (K.X (-(j.val : ℤ))) ≅
      F.obj (Λ j))) ∧
    Nonempty (DerivedCategory.Q.obj K ≅ F.obj Z)

variable {F : C ⥤ DerivedCategory A} [F.Full] [F.Faithful] [F.Additive] [F.CommShift ℤ]
  [F.IsTriangulated] {Λ : Fin 7 → C} {Z : C}

theorem Resolved.filtration (h : Resolved F Λ Z) :
    HasFiniteFiltration Z ((List.finRange 7).reverse.map fun j => (Λ j)⟦(j.val : ℤ)⟧) := by
  obtain ⟨K, hb, hterm, ⟨e⟩⟩ := h
  have hf := (hasFiniteFiltration_of_isZero K (-6) 0 hb).ofIso e
  have heq : (List.range 7).map (fun i => (-6 : ℤ) + i) =
      (List.finRange 7).reverse.map (fun j => -(j.val : ℤ)) := by decide
  have he := congrArg (List.map (shiftedTerm K)) heq
  simp only [List.map_map, Function.comp_def] at he
  change HasFiniteFiltration (F.obj Z)
    ((List.range 7).map fun i => shiftedTerm K ((-6 : ℤ) + i)) at hf
  rw [he] at hf
  refine HasFiniteFiltration.reflectExact F (H := fun j : Fin 7 => shiftedTerm K (-(j.val : ℤ)))
    ?_ hf
  intro j _
  obtain ⟨u⟩ := hterm j
  unfold shiftedTerm
  rw [neg_neg]
  exact ⟨(shiftFunctor _ (j.val : ℤ)).mapIso u ≪≫ ((F.commShiftIso _).app _).symm⟩

variable (k : Type*) [Field k] [Linear k C]

/-- Delete acyclic quotients from a filtered object when computing Hom. -/
theorem remove_acyclic {W X : C} (bad : List C)
    (h : HasFiniteFiltration Z (bad ++ [X])) (hb : ∀ B ∈ bad, ExtVanish W B) :
    Nonempty ((W ⟶ Z) ≃ₗ[k] (W ⟶ X)) := by
  induction bad generalizing Z with
  | nil =>
    cases h with
    | cons T ht h₁ h₂ h₃ htail =>
      subst h₁ h₂ h₃
      cases htail with
      | nil hz =>
        have := (T.isZero₁_iff_isIso₂ ht).mp hz
        exact ⟨CategoryTheory.Linear.homCongr k (Iso.refl W) (asIso T.mor₂)⟩
  | cons B bs ih =>
    cases h with
    | cons T ht h₁ h₂ h₃ htail =>
      subst h₁ h₂ h₃
      obtain ⟨e⟩ := ih htail fun _ hq => hb _ (List.mem_cons_of_mem _ hq)
      have i := extIsoRight_of_third_zero k ht (hb _ List.mem_cons_self) (0 : ℤ)
      let z := shiftFunctorZero C ℤ
      exact ⟨(CategoryTheory.Linear.homCongr k (Iso.refl W) (z.app T.obj₂).symm).trans
        (i.symm.trans ((CategoryTheory.Linear.homCongr k (Iso.refl W) (z.app T.obj₁)).trans e))⟩

theorem Resolved.sections (h : Resolved F Λ Z) (W : C)
    (hv : ∀ j, j ≠ 0 → ExtVanish W (Λ j)) :
    Nonempty ((W ⟶ Z) ≃ₗ[k] (W ⟶ Λ 0)) := by
  have he : (List.finRange 7).reverse = ([6,5,4,3,2,1] : List (Fin 7)) ++ [0] := by decide
  have hf := h.filtration
  rw [he, List.map_append, List.map_singleton] at hf
  obtain ⟨e⟩ := remove_acyclic k (W := W) _ hf (by
    intro B hB
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
    have hj0 : j ≠ 0 := by rintro rfl; revert hj; decide
    exact extVanish_shift_right _ (hv j hj0))
  exact ⟨e.trans (CategoryTheory.Linear.homCongr k (Iso.refl W) ((shiftFunctorZero C ℤ).app _))⟩

end E6Adjoint.SliceResolution
