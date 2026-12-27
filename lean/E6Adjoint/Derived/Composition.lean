-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import E6Adjoint.Derived.EulerFiber
public import E6Adjoint.Derived.EvaluationTriangle

@[expose] public section

/-!
# From multiplication of sections to the evaluation triangle

The geometric data concern the three original Hom spaces. No mutation object,
action on a cone, or surjectivity of a global composition is part of the input.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Pretriangulated
open E6Adjoint.Triangulated E6Adjoint.TriangulatedCalculus
open scoped TensorProduct

namespace E6Adjoint.Derived.EulerFiber

variable {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]

/-- Section spaces at the base point, in coordinates trivializing the line twist.
The input identifies evaluation on each of the three spaces separately, and
requires evaluation to respect composition. The first operator differentiates
a cubic and the second multiplies the resulting quadratic by a linear form. -/
structure SectionData (k : Type*) [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] (E A B : C) extends Data k (E ⟶ A) (A ⟶ B) (E ⟶ B) where
  source : Representation k G (E ⟶ A)
  target : Representation k G (A ⟶ B)
  naturality : ∀ a p q, split (source a p ≫ target a q) = (large.prod small) a (split (p ≫ q))
  restrictP : (E ⟶ A) → Cubic k → ↥(MvPolynomial.homogeneousSubmodule (Fin 6) k 2)
  restrictQ : (A ⟶ B) → ↥(MvPolynomial.homogeneousSubmodule (Fin 6) k 2) → Cubic k
  restrictY : (E ⟶ B) → Cubic k → Cubic k
  restrict_comp : ∀ p q f, restrictY (p ≫ q) f = restrictQ q (restrictP p f)
  contraction : ∀ p f, (restrictP p f).val =
    ∑ j, MvPolynomial.C (evalP p j) * MvPolynomial.pderiv j f.val
  multiplication : ∀ q f, (restrictQ q f).val = form (evalQ q) * f.val
  action_at_point : ∀ y f, restrictY y f = action (toData.matrixAt y) f

namespace SectionData

variable {E A B : C} (s : SectionData k E A B)

theorem fiber : s.toData.FiberFormula (fun p q => p ≫ q) := by
  intro p q f
  rw [← s.action_at_point, s.restrict_comp, s.multiplication, s.contraction]

/-- The composition map extended by bilinearity to the product of section spaces. -/
def productMap (k : Type*) [Field k] [Linear k C] (E A B : C) :
    (E ⟶ A) ⊗[k] (A ⟶ B) →ₗ[k] (E ⟶ B) :=
  TensorProduct.lift (CategoryTheory.Linear.comp (S := k) E A B)

theorem equivariant : s.toData.Equivariant (productMap k E A B) := by
  refine ⟨s.source.tprod s.target, ?_⟩
  intro a t
  induction t using TensorProduct.inductionOn with
  | tmul p q =>
    rw [Representation.tprod_apply, TensorProduct.map_tmul]
    exact s.naturality a p q
  | add x y hx hy => simp only [map_add, hx, hy]

variable [CharZero k]

include s in
theorem composition_surjective [Module.Finite k (E ⟶ A)] [Module.Finite k (A ⟶ B)] :
    Function.Surjective (productMap k E A B) := by
  have := Module.Finite.of_basis ((Module.finBasis k (E ⟶ A)).tensorProduct (Module.finBasis k (A ⟶ B)))
  exact s.toData.surjective _ (fun p q => p ≫ q) s.equivariant
    (fun p q => ⟨p ⊗ₜ[k] q, rfl⟩) s.fiber

include s in
/-- Since every section product factors through the evaluation arrow, the
whole image of the tensor product does. The argument uses only finite sums. -/
theorem postcomp_surjective [Module.Finite k (E ⟶ A)] [Module.Finite k (A ⟶ B)]
    {W : C} (f : W ⟶ B) (hf : ∀ u : A ⟶ B, ∃ v : A ⟶ W, v ≫ f = u) :
    Function.Surjective (fun g : E ⟶ W => g ≫ f) := by
  intro y
  obtain ⟨t, rfl⟩ := s.composition_surjective y
  induction t using TensorProduct.inductionOn with
  | tmul p q =>
    obtain ⟨v, hv⟩ := hf q
    exact ⟨p ≫ v, by change (p ≫ v) ≫ f = p ≫ q; rw [Category.assoc, hv]⟩
  | add x y hx hy =>
    obtain ⟨g, hg⟩ := hx
    obtain ⟨h, hh⟩ := hy
    exact ⟨g + h, by dsimp at *; rw [Preadditive.add_comp, hg, hh, map_add]⟩

end SectionData

section Mutation

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [CharZero k]

/-- The evaluation triangle and the full Hom computation used in Proposition 5.4.
The 27 sections and all their compositions are enough to compute the first map. -/
theorem evaluation_and_composition (E A B : C) (s : SectionData k E A B)
    (hA : IsExceptional k A)
    (hAB : Module.Finite k (A ⟶ B)) (hEA : Module.Finite k (E ⟶ A))
    (dAB : Module.finrank k (A ⟶ B) = 27) (dEA : Module.finrank k (E ⟶ A) = 27)
    (extAB : ∀ p : ℤ, p ≠ 0 → Subsingleton (A ⟶ B⟦p⟧))
    (extEA : ∀ p : ℤ, p ≠ 0 → Subsingleton (E ⟶ A⟦p⟧))
    (extEB : ∀ p : ℤ, p ≠ 0 → Subsingleton (E ⟶ B⟦p⟧)) :
    ∃ (W K : C) (tri : Triangle C) (h1 : tri.obj₁ = W) (h2 : tri.obj₂ = B) (_ : tri.obj₃ = K),
      tri ∈ distTriang C ∧
      triangulatedSpan (fun Y => Y = A) W ∧ ExtVanish A K ∧
      (∀ p : ℤ, p ≠ 0 → Subsingleton (E ⟶ W⟦p⟧)) ∧
      (∀ p : ℤ, p ≠ 0 → Subsingleton (E ⟶ B⟦p⟧)) ∧
      Module.Finite k (E ⟶ W) ∧ Module.Finite k (E ⟶ B) ∧
      Module.finrank k (E ⟶ W) = 729 ∧ Module.finrank k (E ⟶ B) = 728 ∧
      Function.Surjective (fun v : E ⟶ W => v ≫ eqToHom h1.symm ≫ tri.mor₁ ≫ eqToHom h2) := by
  obtain ⟨W, K, f, g, h, hTri, hW, hK, hExt, hFin, hDim, hFactor⟩ :=
    exists_evaluation_triangle k E A B hA hAB hEA dAB dEA extAB extEA
  refine ⟨W, K, Triangle.mk f g h, rfl, rfl, rfl, hTri, hW, hK, hExt, extEB,
    hFin, s.toData.finite, hDim, s.toData.finrank, ?_⟩
  simpa using s.postcomp_surjective f hFactor

end Mutation

end E6Adjoint.Derived.EulerFiber
