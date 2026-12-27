-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import E6Adjoint.Foundations.TriangulatedCalculus

@[expose] public section

/-!
# Rigidity of the contact triangles

For a distinguished triangle `A → B → D`, restriction to `A` determines maps
from `B` into the right orthogonal of `D`. Dually, projection to `D` determines
maps to `B` from the left orthogonal of `A`. When `B` itself belongs to the
respective orthogonal, this characterizes it up to isomorphism. We apply the
two descriptions successively to the tangent bundle and its extension.
-/

open CategoryTheory CategoryTheory.Limits Pretriangulated

namespace E6Adjoint.TriangulatedCalculus

variable {C : Type*} [Category C] [HasShift C ℤ]

/-- The degree-zero consequence of vanishing in all shifts. -/
lemma ExtVanish.subsingleton_hom {X Y : C} (h : ExtVanish X Y) : Subsingleton (X ⟶ Y) :=
  ((shiftFunctorZero C ℤ).app Y).homToEquiv.subsingleton_congr.mp (h 0)

variable [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] {T U : Triangle C}

/-- Restriction to the first vertex is bijective for targets right orthogonal to the third. -/
lemma bijective_precomp_mor₁_of_extVanish (hT : T ∈ distTriang C) {X : C}
    (h : ExtVanish T.obj₃ X) :
    Function.Bijective (fun f : T.obj₂ ⟶ X => T.mor₁ ≫ f) := by
  constructor
  · intro f g hfg
    have hz : T.mor₁ ≫ (f - g) = 0 := by
      rw [Preadditive.comp_sub]
      exact sub_eq_zero.mpr hfg
    obtain ⟨u, hu⟩ := T.yoneda_exact₂ hT (f - g) hz
    apply sub_eq_zero.mp
    rw [hu, h.subsingleton_hom.elim u 0, comp_zero]
  · intro f
    obtain ⟨g, hg⟩ := T.invRotate.yoneda_exact₂ (inv_rot_of_distTriang T hT) f
      ((extVanish_shift_left (-1) h).subsingleton_hom.elim _ _)
    exact ⟨g, hg.symm⟩

/-- Projection to the third vertex is bijective for sources left orthogonal to the first. -/
lemma bijective_postcomp_mor₂_of_extVanish (hT : T ∈ distTriang C) {X : C}
    (h : ExtVanish X T.obj₁) :
    Function.Bijective (fun f : X ⟶ T.obj₂ => f ≫ T.mor₂) := by
  constructor
  · intro f g hfg
    have hz : (f - g) ≫ T.mor₂ = 0 := by
      rw [Preadditive.sub_comp]
      exact sub_eq_zero.mpr hfg
    obtain ⟨u, hu⟩ := T.coyoneda_exact₂ hT (f - g) hz
    apply sub_eq_zero.mp
    rw [hu, h.subsingleton_hom.elim u 0, zero_comp]
  · intro f
    obtain ⟨g, hg⟩ := T.coyoneda_exact₃ hT f ((h 1).elim _ _)
    exact ⟨g, hg.symm⟩

/-- Two middle vertices right orthogonal to the common third vertex are isomorphic
if the first vertices are isomorphic. -/
theorem middle_iso_of_extVanish_third_middle (hT : T ∈ distTriang C) (hU : U ∈ distTriang C)
    (e₁ : T.obj₁ ≅ U.obj₁) (e₃ : T.obj₃ ≅ U.obj₃)
    (h : ExtVanish T.obj₃ T.obj₂) (h' : ExtVanish U.obj₃ U.obj₂) :
    Nonempty (T.obj₂ ≅ U.obj₂) := by
  obtain ⟨f, hf⟩ := (bijective_precomp_mor₁_of_extVanish hT
    (extVanish_of_iso_left e₃.symm h')).surjective (e₁.hom ≫ U.mor₁)
  obtain ⟨g, hg⟩ := (bijective_precomp_mor₁_of_extVanish hU
    (extVanish_of_iso_left e₃ h)).surjective (e₁.inv ≫ T.mor₁)
  dsimp only at hf hg
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · apply (bijective_precomp_mor₁_of_extVanish hT h).injective
    change T.mor₁ ≫ f ≫ g = T.mor₁ ≫ 𝟙 _
    rw [← Category.assoc, hf, Category.assoc, hg, Iso.hom_inv_id_assoc, Category.comp_id]
  · apply (bijective_precomp_mor₁_of_extVanish hU h').injective
    change U.mor₁ ≫ g ≫ f = U.mor₁ ≫ 𝟙 _
    rw [← Category.assoc, hg, Category.assoc, hf, Iso.inv_hom_id_assoc, Category.comp_id]

/-- Two middle vertices left orthogonal to the common first vertex are isomorphic
if the third vertices are isomorphic. -/
theorem middle_iso_of_extVanish_middle_first (hT : T ∈ distTriang C) (hU : U ∈ distTriang C)
    (e₁ : T.obj₁ ≅ U.obj₁) (e₃ : T.obj₃ ≅ U.obj₃)
    (h : ExtVanish T.obj₂ T.obj₁) (h' : ExtVanish U.obj₂ U.obj₁) :
    Nonempty (T.obj₂ ≅ U.obj₂) := by
  obtain ⟨f, hf⟩ := (bijective_postcomp_mor₂_of_extVanish hU
    (extVanish_of_iso_right e₁ h)).surjective (T.mor₂ ≫ e₃.hom)
  obtain ⟨g, hg⟩ := (bijective_postcomp_mor₂_of_extVanish hT
    (extVanish_of_iso_right e₁.symm h')).surjective (U.mor₂ ≫ e₃.inv)
  dsimp only at hf hg
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · apply (bijective_postcomp_mor₂_of_extVanish hT h).injective
    change (f ≫ g) ≫ T.mor₂ = 𝟙 _ ≫ T.mor₂
    rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · apply (bijective_postcomp_mor₂_of_extVanish hU h').injective
    change (g ≫ f) ≫ U.mor₂ = 𝟙 _ ≫ U.mor₂
    rw [Category.assoc, hf, ← Category.assoc, hg, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp]

/-- An exact autoequivalence fixing `O`, `Sw4` and `O1` fixes the middle of
`O → Ttilde → TX` by first recovering `TX` from `Sw4 → TX → O1`. -/
theorem contactRigidity (σ : C ≌ C) [σ.functor.CommShift ℤ] [σ.functor.IsTriangulated]
    {triExt triTan : Triangle C}
    (hExt : triExt ∈ distTriang C) (hTan : triTan ∈ distTriang C)
    (hTX : triExt.obj₃ = triTan.obj₂)
    (hO : Nonempty (σ.functor.obj triExt.obj₁ ≅ triExt.obj₁))
    (hSw4 : Nonempty (σ.functor.obj triTan.obj₁ ≅ triTan.obj₁))
    (hO1 : Nonempty (σ.functor.obj triTan.obj₃ ≅ triTan.obj₃))
    (hExtV : ExtVanish triExt.obj₂ triExt.obj₁)
    (hTanV : ExtVanish triTan.obj₃ triTan.obj₂) :
    Nonempty (σ.functor.obj triExt.obj₂ ≅ triExt.obj₂) := by
  obtain ⟨eO⟩ := hO
  obtain ⟨eSw4⟩ := hSw4
  obtain ⟨eO1⟩ := hO1
  have hFixedTX : Nonempty (σ.functor.obj triExt.obj₃ ≅ triExt.obj₃) := by
    rw [hTX]
    exact middle_iso_of_extVanish_third_middle (σ.functor.map_distinguished _ hTan) hTan
      eSw4 eO1 (extVanish_of_equiv σ hTanV) hTanV
  obtain ⟨eTX⟩ := hFixedTX
  exact middle_iso_of_extVanish_middle_first (σ.functor.map_distinguished _ hExt) hExt
    eO eTX (extVanish_of_equiv σ hExtV) hExtV

end E6Adjoint.TriangulatedCalculus
