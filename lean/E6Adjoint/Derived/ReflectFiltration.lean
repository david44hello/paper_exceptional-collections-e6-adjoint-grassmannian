-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 1.00. Reflection of finite filtrations along fully faithful exact functors.
module

public import E6Adjoint.Derived.CayleyTransfer

@[expose] public section

open CategoryTheory CategoryTheory.Limits Pretriangulated

namespace E6Adjoint.TriangulatedCalculus.HasFiniteFiltration

variable {C D : Type*}
  [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Category D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A fully faithful exact functor reflects a filtration with prescribed lifts of
its graded pieces. Only indices occurring in the filtration need a comparison. -/
theorem reflectExact (F : C ⥤ D) [F.Full] [F.Faithful] [F.Additive]
    [F.CommShift ℤ] [F.IsTriangulated] {α : Type*} {X : C} {indices : List α}
    {G : α → C} {H : α → D} (e : ∀ i ∈ indices, Nonempty (H i ≅ F.obj (G i)))
    (h : HasFiniteFiltration (F.obj X) (indices.map H)) :
    HasFiniteFiltration X (indices.map G) := by
  induction indices generalizing X with
  | nil =>
    cases h with
    | nil hz => exact .nil (IsZero.of_full_of_faithful_of_isZero F X hz)
  | cons i indices ih =>
    obtain ⟨ei⟩ := e i List.mem_cons_self
    cases h with
    | cons T hT h₁ h₂ h₃ hY =>
      subst h₁
      let e₂ := eqToIso h₂
      let e₃ := eqToIso h₃ ≪≫ ei
      -- Lift the quotient map and complete it as the second arrow of a triangle.
      let f : X ⟶ G i := F.preimage (e₂.inv ≫ T.mor₂ ≫ e₃.hom)
      obtain ⟨Y, a, b, hU⟩ := distinguished_cocone_triangle₁ f
      let U := Triangle.mk a f b
      have comm : T.mor₂ ≫ e₃.hom = e₂.hom ≫ F.map f := by simp [f]
      -- After rotation, the third components identify the shifted tail objects.
      let comparison := isoTriangleOfIso₁₂ T.rotate (F.mapTriangle.obj U).rotate
        (rot_of_distTriang _ hT) (rot_of_distTriang _ (F.map_distinguished U hU)) e₂ e₃ comm
      let tailIso : T.obj₁ ≅ F.obj Y :=
        (shiftFunctor D (1 : ℤ)).preimageIso (Triangle.π₃.mapIso comparison)
      exact extendIso U hU (Iso.refl _) (Iso.refl _)
        (ih (fun j hj => e j (List.mem_cons_of_mem _ hj)) (hY.ofIso tailIso))

end E6Adjoint.TriangulatedCalculus.HasFiniteFiltration
