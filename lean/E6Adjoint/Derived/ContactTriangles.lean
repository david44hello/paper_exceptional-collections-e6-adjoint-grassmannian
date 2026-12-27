-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import E6Adjoint.Foundations.TriangulatedCalculus
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

@[expose] public section

/-!
# Transporting extensions and their connecting maps

The non-splitting condition is on the original short exact sequence. A
fully faithful exact embedding detects the corresponding triangle. Exact
equivalences transport it to all twists, including the nonzero boundary.
-/

open CategoryTheory CategoryTheory.Limits Pretriangulated
noncomputable section

namespace E6Adjoint.Contact

variable {C D : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Category D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Objects of a distinguished triangle, optionally recording non-splitting. -/
def Extension (ns : Prop) (A B Z : C) : Prop :=
  ∃ (f : A ⟶ B) (g : B ⟶ Z) (δ : Z ⟶ A⟦(1 : ℤ)⟧),
    Triangle.mk f g δ ∈ distTriang C ∧ (ns → δ ≠ 0)

namespace Extension

variable {ns : Prop} {A B Z A' B' Z' : C}

theorem transport (h : Extension ns A B Z) (a : A ≅ A') (b : B ≅ B') (z : Z ≅ Z') :
    Extension ns A' B' Z' := by
  obtain ⟨f, g, δ, ht, hn⟩ := h
  refine ⟨a.inv ≫ f ≫ b.hom, b.inv ≫ g ≫ z.hom, z.inv ≫ δ ≫ a.hom⟦(1 : ℤ)⟧', ?_, ?_⟩
  · refine isomorphic_distinguished _ ht _ (Triangle.isoMk _ _ a.symm b.symm z.symm ?_ ?_ ?_)
    all_goals simp [Category.assoc, ← Functor.map_comp]
  · intro hns hz
    apply hn hns
    have h₁ : δ ≫ a.hom⟦(1 : ℤ)⟧' = 0 := (cancel_epi z.inv).mp (by simpa using hz)
    exact (cancel_mono (a.hom⟦(1 : ℤ)⟧')).mp (by simpa using h₁)

theorem map (h : Extension ns A B Z) (F : C ⥤ D) [F.Additive] [F.Faithful]
    [F.CommShift ℤ] [F.IsTriangulated] : Extension ns (F.obj A) (F.obj B) (F.obj Z) := by
  obtain ⟨f, g, δ, ht, hn⟩ := h
  refine ⟨_, _, _, F.map_distinguished _ ht, ?_⟩
  intro hns hz
  apply hn hns
  have hzero : F.map δ = 0 :=
    (cancel_mono ((F.commShiftIso (1 : ℤ)).hom.app A)).mp (by simpa using hz)
  exact F.map_injective (by simpa using hzero)

theorem iterate (h : Extension ns A B Z) (F : C ⥤ C) [F.Additive] [F.Faithful]
    [F.CommShift ℤ] [F.IsTriangulated] (n : ℕ) :
    Extension ns (F.obj^[n] A) (F.obj^[n] B) (F.obj^[n] Z) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.map F

/-- Pull the three maps back along a full triangulated embedding. -/
theorem lift (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful]
    [F.CommShift ℤ] [F.IsTriangulated]
    (h : Extension ns (F.obj A) (F.obj B) (F.obj Z)) : Extension ns A B Z := by
  obtain ⟨f, g, δ, ht, hn⟩ := h
  let δ' := F.preimage (δ ≫ (F.commShiftIso (1 : ℤ)).inv.app A)
  refine ⟨F.preimage f, F.preimage g, δ', ?_, ?_⟩
  · rw [← F.map_distinguished_iff]
    change Triangle.mk (F.map (F.preimage f)) (F.map (F.preimage g))
      (F.map δ' ≫ (F.commShiftIso (1 : ℤ)).hom.app A) ∈ distTriang D
    simpa [δ', Category.assoc] using ht
  · intro hns heq
    have h₁ := congrArg F.map heq
    simp only [δ', Functor.map_preimage, Functor.map_zero] at h₁
    exact hn hns ((cancel_mono ((F.commShiftIso (1 : ℤ)).inv.app A)).mp (by simpa using h₁))

theorem of_shortExact {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜]
    {S : ShortComplex 𝒜} (hS : S.ShortExact) (hn : ns → ¬ ∃ s, s ≫ S.g = 𝟙 S.X₃) :
    Extension ns ((DerivedCategory.singleFunctor 𝒜 0).obj S.X₁)
      ((DerivedCategory.singleFunctor 𝒜 0).obj S.X₂)
      ((DerivedCategory.singleFunctor 𝒜 0).obj S.X₃) := by
  let F := DerivedCategory.singleFunctor 𝒜 0
  refine ⟨_, _, _, hS.singleTriangle_distinguished, ?_⟩
  intro hns hz
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ _ hS.singleTriangle_distinguished
    (𝟙 (F.obj S.X₃)) (by rw [Category.id_comp]; exact hz)
  refine hn hns ⟨F.preimage s, F.map_injective ?_⟩
  rw [Functor.map_comp, Functor.map_preimage, F.map_id]
  exact hs.symm

end Extension

/-- A nonzero boundary out of a one-dimensional endomorphism space and
into a one-dimensional Ext space gives a bijection. Fullness of shift is
sufficient, even without assuming that the shift functor is k-linear. -/
theorem boundary_bijective {k : Type*} [Field k] [Linear k C]
    {A Z : C} (e : (A ⟶ A) ≃ₗ[k] k) (d : (Z ⟶ A⟦(1 : ℤ)⟧) ≃ₗ[k] k)
    (δ : Z ⟶ A⟦(1 : ℤ)⟧) (hn : δ ≠ 0) :
    Function.Bijective (fun f : A ⟶ A => δ ≫ f⟦(1 : ℤ)⟧') := by
  let F := shiftFunctor C (1 : ℤ)
  constructor
  · intro f g heq
    change δ ≫ F.map f = δ ≫ F.map g at heq
    by_contra h
    have h' : e (f - g) ≠ 0 := (map_ne_zero_iff e e.injective).mpr (sub_ne_zero.mpr h)
    let c := e (𝟙 A) / e (f - g)
    have hid : (f - g) ≫ (c • 𝟙 A) = 𝟙 A := by
      rw [Linear.comp_smul, Category.comp_id]
      apply e.injective
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h']
    have hz : δ ≫ F.map (f - g) = 0 := by
      rw [Functor.map_sub, Preadditive.comp_sub, heq, sub_self]
    apply hn
    calc
      δ = δ ≫ F.map (𝟙 A) := by rw [F.map_id]; exact (Category.comp_id δ).symm
      _ = 0 := by rw [← hid, Functor.map_comp, ← Category.assoc, hz, zero_comp]
  · intro v
    have hd : d δ ≠ 0 := (map_ne_zero_iff d d.injective).mpr hn
    let c := d v / d δ
    refine ⟨F.preimage (c • 𝟙 (F.obj A)), ?_⟩
    change δ ≫ F.map _ = v
    rw [Functor.map_preimage, Linear.comp_smul, Category.comp_id]
    apply d.injective
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hd]

end E6Adjoint.Contact
