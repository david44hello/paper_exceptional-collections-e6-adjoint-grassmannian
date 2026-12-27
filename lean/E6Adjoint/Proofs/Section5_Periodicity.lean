-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Geometry.Section5Pinning
public import E6Adjoint.Proofs.Section4_Fullness

@[expose] public section

/-!
# Section 5 (Part I) of the paper: Lemmas 5.1–5.2, Equation (5.4), Propositions 5.3–5.4, and Theorem 5.5

The proofs are conditional on the displayed hypotheses. Proposition 5.4 uses
the base-point identifications in `PrintedInputsThm12.section_at_point` and
the degree-zero BBW input. The global composition is proved surjective.

1. **Lemma 5.1 (`lemma_5_1_direct_residual`):** `E := 𝒮^{3ω₁}(-1)` and `F := 𝒮^{3ω₆}(-1)` lie
   directly in `ℛ = 𝒩^⊥` and satisfy `Ext^•(E, F) = Ext^•(F, E) = 0`.
2. **Lemma 5.2 (`lemma_5_2_tauR_powers`, `lemma_5_2_serre_inv_obj`):**
   - For every `A ∈ ℛ` and `0 ≤ m ≤ 11`, `(τ_ℛ^m A).obj ≅ L_𝒩(T^m A.obj)` (proved by induction
     using Verdier's octahedral property `[Ver96]` + `leftMutationObj_iso_of_distTriangle`).
   - For every `A ∈ ℛ`, `𝕊_ℛ⁻¹(A) ≅ (τ_ℛ^{11} A)[-21]` (proved by adjunction `(5.1)` +
     Serre duality on `X` + Yoneda's lemma).
3. **Equation (5.4) (`eq_5_4_C6_full_exceptional`):** `𝒞₆ = (F₂, F₃, E₁, F₄, E₂, E₃)` is a
   full 6-object exceptional collection in `ℛ` (proved from `theorem_1_1_part2`!).
4. **Proposition 5.3 (`prop_5_3_ext_table`):** complete 12-column `Ext^•_ℛ(τ_ℛ^k X, Y)` table
   for all `0 ≤ k ≤ 11` and `X, Y ∈ {E, F}`.
5. **Proposition 5.4 (`prop_5_4_adjacent_ext`):** `Ext^{-1}_ℛ(E, τ_ℛ E) ≃ₗ[k] k`, all other
   degrees `0` (proved via LES + rank-nullity `729 - 728 = 1`!).
6. **Theorem 5.5 (`theorem_5_5_periodicity`):** `τ_ℛ^6 F ≅ E[11]`, `τ_ℛ^6 E ≅ F[11]`,
   `τ_ℛ^{12} E ≅ E[22]`, `τ_ℛ^{12} F ≅ F[22]`, and `𝕊_ℛ(E_k) ≅ E_{k+1}[-1]`, `𝕊_ℛ(F_k) ≅ F_{k+1}[-1]`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Pretriangulated
open scoped ZeroObject
open E6Adjoint.Triangulated E6Adjoint.TriangulatedCalculus E6Adjoint.Bundles
open E6Adjoint.GroupScheme E6Adjoint.Geometry E6Adjoint.MainStatements
open E6Adjoint.Combinatorics E6Adjoint.Pinning E6Adjoint.Section5Pinning
open E6Adjoint.Proofs.Section3 E6Adjoint.Proofs.Section4

namespace E6Adjoint.Proofs.Section5

universe u

section Periodicity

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

abbrev B0_def := blockB0 D
  (pureCohObj (structureSheaf D.X.X) hCore.cohO)
  (pureCohObj D.tildeTangent hCore.cohTtilde)
  (pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1)
  (pureCohObj (D.S_bundle (1 • fundWeight 5) (isLP2Dominant_nsmul_omega6 1)) hCore.cohSw6)
  (pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1)
  (pureCohObj (D.S_bundle (2 • fundWeight 5) (isLP2Dominant_nsmul_omega6 2)) hCore.cohS2w6)

abbrev N_def := rectLefschetzSpan D T (B0_def D hCore)
abbrev R_def := residualCategory (N_def D hCore T)

private lemma zero_eq_zero_hom {X Y : BoundedCoherentDerived D.X.X}
    {z1 z2 : HasZeroMorphisms (BoundedCoherentDerived D.X.X)} :
    @OfNat.ofNat (X ⟶ Y) 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ z1 X Y)) =
    @OfNat.ofNat (X ⟶ Y) 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ z2 X Y)) := by
  cases Subsingleton.elim z1 z2; rfl

/-! ### 0. Helper: `functorPow` basic properties and `ℛ.ι` Ext-transfer -/

lemma functorPow_succ_obj {𝒞 : Type*} [Category 𝒞] (F : 𝒞 ⥤ 𝒞) (n : ℕ) (X : 𝒞) :
    (functorPow F (n + 1)).obj X = F.obj ((functorPow F n).obj X) := rfl

/-- `functorPow F n` is exact (`Additive`, `CommShift`, `IsTriangulated`, `Linear`) whenever `F` is. -/
def functorPow_additive {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] (F : 𝒞 ⥤ 𝒞) [F.Additive] :
    ∀ n : ℕ, (functorPow F n).Additive
  | 0 => inferInstanceAs ((𝟭 𝒞).Additive)
  | n + 1 =>
    letI := functorPow_additive F n
    inferInstanceAs ((functorPow F n ⋙ F).Additive)

def functorPow_linear {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear k 𝒞]
    (F : 𝒞 ⥤ 𝒞) [F.Additive] [F.Linear k] :
    ∀ n : ℕ, (functorPow F n).Linear k
  | 0 => inferInstanceAs ((𝟭 𝒞).Linear k)
  | n + 1 =>
    letI := functorPow_additive F n
    letI := functorPow_linear F n
    inferInstanceAs ((functorPow F n ⋙ F).Linear k)

def functorPow_commShift {𝒞 : Type*} [Category 𝒞] [HasShift 𝒞 ℤ]
    (F : 𝒞 ⥤ 𝒞) [F.CommShift ℤ] :
    ∀ n : ℕ, (functorPow F n).CommShift ℤ
  | 0 => inferInstanceAs ((𝟭 𝒞).CommShift ℤ)
  | n + 1 =>
    letI := functorPow_commShift F n
    inferInstanceAs ((functorPow F n ⋙ F).CommShift ℤ)

/-- For any equivalence `E : 𝒞 ≌ 𝒞`, `(functorPow E.functor n)` and `(functorPow E.inverse n)`
form an equivalence `functorPowEquiv E n : 𝒞 ≌ 𝒞`! -/
def functorPowEquiv {𝒞 : Type*} [Category 𝒞] (E : 𝒞 ≌ 𝒞) : ∀ n : ℕ, 𝒞 ≌ 𝒞
  | 0 => CategoryTheory.Equivalence.refl
  | n + 1 => (functorPowEquiv E n).trans E

lemma functorPowEquiv_functor {𝒞 : Type*} [Category 𝒞] (E : 𝒞 ≌ 𝒞) (n : ℕ) :
    (functorPowEquiv E n).functor = functorPow E.functor n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [functorPowEquiv, functorPow, ih]

def functorPowEquiv_functor_additive {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    (E : 𝒞 ≌ 𝒞) [E.functor.Additive] : ∀ n : ℕ, (functorPowEquiv E n).functor.Additive
  | 0 => inferInstanceAs ((𝟭 𝒞).Additive)
  | n + 1 =>
    letI := functorPowEquiv_functor_additive E n
    inferInstanceAs (((functorPowEquiv E n).functor ⋙ E.functor).Additive)

def functorPowEquiv_functor_linear {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear k 𝒞]
    (E : 𝒞 ≌ 𝒞) [E.functor.Additive] [E.functor.Linear k] :
    ∀ n : ℕ, (functorPowEquiv E n).functor.Linear k
  | 0 => inferInstanceAs ((𝟭 𝒞).Linear k)
  | n + 1 =>
    letI := functorPowEquiv_functor_additive E n
    letI := functorPowEquiv_functor_linear E n
    inferInstanceAs (((functorPowEquiv E n).functor ⋙ E.functor).Linear k)

def functorPowEquiv_functor_commShift {𝒞 : Type*} [Category 𝒞] [HasShift 𝒞 ℤ]
    (E : 𝒞 ≌ 𝒞) [E.functor.CommShift ℤ] : ∀ n : ℕ, (functorPowEquiv E n).functor.CommShift ℤ
  | 0 => inferInstanceAs ((𝟭 𝒞).CommShift ℤ)
  | n + 1 =>
    letI := functorPowEquiv_functor_commShift E n
    inferInstanceAs (((functorPowEquiv E n).functor ⋙ E.functor).CommShift ℤ)

def functorPowEquiv_inverse_additive {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    (E : 𝒞 ≌ 𝒞) [E.inverse.Additive] : ∀ n : ℕ, (functorPowEquiv E n).inverse.Additive
  | 0 => inferInstanceAs ((𝟭 𝒞).Additive)
  | n + 1 =>
    letI := functorPowEquiv_inverse_additive E n
    inferInstanceAs ((E.inverse ⋙ (functorPowEquiv E n).inverse).Additive)

def functorPowEquiv_inverse_linear {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear k 𝒞]
    (E : 𝒞 ≌ 𝒞) [E.inverse.Additive] [E.inverse.Linear k] :
    ∀ n : ℕ, (functorPowEquiv E n).inverse.Linear k
  | 0 => inferInstanceAs ((𝟭 𝒞).Linear k)
  | n + 1 =>
    letI := functorPowEquiv_inverse_additive E n
    letI := functorPowEquiv_inverse_linear E n
    inferInstanceAs ((E.inverse ⋙ (functorPowEquiv E n).inverse).Linear k)

def functorPowEquiv_inverse_commShift {𝒞 : Type*} [Category 𝒞] [HasShift 𝒞 ℤ]
    (E : 𝒞 ≌ 𝒞) [E.inverse.CommShift ℤ] : ∀ n : ℕ, (functorPowEquiv E n).inverse.CommShift ℤ
  | 0 => inferInstanceAs ((𝟭 𝒞).CommShift ℤ)
  | n + 1 =>
    letI := functorPowEquiv_inverse_commShift E n
    inferInstanceAs ((E.inverse ⋙ (functorPowEquiv E n).inverse).CommShift ℤ)

def functorPowEquiv_inverse_isTriangulated {𝒞 : Type*} [Category 𝒞] [HasZeroObject 𝒞]
    [HasShift 𝒞 ℤ] [Preadditive 𝒞] [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞]
    (E : 𝒞 ≌ 𝒞) [E.inverse.Additive] [E.inverse.CommShift ℤ] [E.inverse.IsTriangulated] :
    ∀ n : ℕ, letI := functorPowEquiv_inverse_commShift E n; (functorPowEquiv E n).inverse.IsTriangulated
  | 0 => inferInstanceAs ((𝟭 𝒞).IsTriangulated)
  | n + 1 => by
    letI := functorPowEquiv_inverse_additive E n
    letI := functorPowEquiv_inverse_commShift E n
    letI := functorPowEquiv_inverse_isTriangulated E n
    exact inferInstanceAs ((E.inverse ⋙ (functorPowEquiv E n).inverse).IsTriangulated)

def whiskerRightIso {𝒞 𝒟 ℰ : Type*} [Category 𝒞] [Category 𝒟] [Category ℰ]
    {F G : 𝒞 ⥤ 𝒟} (e : F ≅ G) (H : 𝒟 ⥤ ℰ) :
    F ⋙ H ≅ G ⋙ H :=
  NatIso.ofComponents (fun X => H.mapIso (e.app X)) fun f => by
    dsimp; rw [← H.map_comp, ← H.map_comp, e.hom.naturality]

def whiskerLeftIso {𝒞 𝒟 ℰ : Type*} [Category 𝒞] [Category 𝒟] [Category ℰ]
    (H : 𝒞 ⥤ 𝒟) {F G : 𝒟 ⥤ ℰ} (e : F ≅ G) :
    H ⋙ F ≅ H ⋙ G :=
  NatIso.ofComponents (fun X => e.app (H.obj X)) fun f => e.hom.naturality (H.map f)

/-- Natural isomorphism `functorPow F (a + b) ≅ functorPow F a ⋙ functorPow F b`. -/
def functorPow_add_iso {𝒞 : Type*} [Category 𝒞] (F : 𝒞 ⥤ 𝒞) (a : ℕ) :
    ∀ b : ℕ, functorPow F (a + b) ≅ functorPow F a ⋙ functorPow F b
  | 0 => (Functor.rightUnitor _).symm
  | b + 1 =>
      (whiskerRightIso (functorPow_add_iso F a b) F) ≪≫ Functor.associator _ _ _

/-- Commutativity of `functorPow F n` with `F`: `F ⋙ functorPow F n ≅ functorPow F n ⋙ F`. -/
def functorPow_comm_self {𝒞 : Type*} [Category 𝒞] (F : 𝒞 ⥤ 𝒞) :
    ∀ n : ℕ, F ⋙ functorPow F n ≅ functorPow F n ⋙ F
  | 0 => Functor.rightUnitor F ≪≫ (Functor.leftUnitor F).symm
  | n + 1 =>
      (Functor.associator F (functorPow F n) F).symm ≪≫
        whiskerRightIso (functorPow_comm_self F n) F

/-- Functoriality of `functorPow` on natural isomorphisms: `F ≅ G → functorPow F n ≅ functorPow G n`. -/
def functorPow_iso {𝒞 : Type*} [Category 𝒞] {F G : 𝒞 ⥤ 𝒞} (e : F ≅ G) :
    ∀ n : ℕ, functorPow F n ≅ functorPow G n
  | 0 => Iso.refl _
  | n + 1 => whiskerRightIso (functorPow_iso e n) F ≪≫ whiskerLeftIso (functorPow G n) e

/-- `k`-linear Hom-equivalence induced by a fully faithful exact `k`-linear functor `ι : 𝒞 ⥤ 𝒟`. -/
def extEquiv_of_fullyFaithful {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    [HasZeroObject 𝒞] [HasShift 𝒞 ℤ] [Preadditive 𝒞] [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive]
    [Pretriangulated 𝒞] [Linear k 𝒞]
    [HasZeroObject 𝒟] [HasShift 𝒟 ℤ] [Preadditive 𝒟] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
    [Pretriangulated 𝒟] [Linear k 𝒟]
    (ι : 𝒞 ⥤ 𝒟) [ι.Full] [ι.Faithful] [ι.Additive] [ι.Linear k] [ι.CommShift ℤ]
    (A B : 𝒞) (p : ℤ) :
    (A ⟶ B⟦p⟧) ≃ₗ[k] (ι.obj A ⟶ (ι.obj B)⟦p⟧) :=
  { toFun := fun f => ι.map f ≫ ((ι.commShiftIso p).app B).hom
    invFun := fun g => ι.preimage (g ≫ ((ι.commShiftIso p).app B).inv)
    left_inv := fun f => by
      dsimp only
      apply ι.map_injective
      rw [ι.map_preimage, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    right_inv := fun g => by
      dsimp only
      rw [ι.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    map_add' := fun f g => by rw [Functor.map_add, Preadditive.add_comp]
    map_smul' := fun r f => by rw [Functor.map_smul, Linear.smul_comp]; rfl }

/-- `k`-linear Hom-equivalence induced by an exact `k`-linear equivalence `Φ : 𝒞 ≌ 𝒞`. -/
def extEquiv_of_equiv {𝒞 : Type*} [Category 𝒞]
    [HasZeroObject 𝒞] [HasShift 𝒞 ℤ] [Preadditive 𝒞] [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive]
    [Pretriangulated 𝒞] [Linear k 𝒞]
    (Φ : 𝒞 ≌ 𝒞) [Φ.functor.Additive] [Φ.functor.Linear k] [Φ.functor.CommShift ℤ]
    (A B : 𝒞) (p : ℤ) :
    (A ⟶ B⟦p⟧) ≃ₗ[k] (Φ.functor.obj A ⟶ (Φ.functor.obj B)⟦p⟧) :=
  extEquiv_of_fullyFaithful (k := k) Φ.functor A B p

/-- `k`-linear Hom-equivalence induced by isomorphisms `A ≅ A'` and `B ≅ B'`. -/
def extEquiv_of_isos {𝒞 : Type*} [Category 𝒞]
    [HasZeroObject 𝒞] [HasShift 𝒞 ℤ] [Preadditive 𝒞] [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive]
    [Pretriangulated 𝒞] [Linear k 𝒞]
    {A A' B B' : 𝒞} (eA : A ≅ A') (eB : B ≅ B') (p : ℤ) :
    (A ⟶ B⟦p⟧) ≃ₗ[k] (A' ⟶ B'⟦p⟧) :=
  { toFun := fun f => eA.inv ≫ f ≫ (shiftFunctor 𝒞 p).map eB.hom
    invFun := fun g => eA.hom ≫ g ≫ (shiftFunctor 𝒞 p).map eB.inv
    left_inv := fun f => by simp [Category.assoc, ← Functor.map_comp]
    right_inv := fun g => by simp [Category.assoc, ← Functor.map_comp]
    map_add' := fun f g => by simp [Preadditive.add_comp, Preadditive.comp_add]
    map_smul' := fun r f => by simp [Linear.smul_comp, Linear.comp_smul] }

/-- `IsExceptional` transfers back along a fully faithful exact `k`-linear functor `ι`. -/
lemma isExceptional_of_fullyFaithful {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    [HasZeroObject 𝒞] [HasShift 𝒞 ℤ] [Preadditive 𝒞] [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive]
    [Pretriangulated 𝒞] [Linear k 𝒞]
    [HasZeroObject 𝒟] [HasShift 𝒟 ℤ] [Preadditive 𝒟] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
    [Pretriangulated 𝒟] [Linear k 𝒟]
    (ι : 𝒞 ⥤ 𝒟) [ι.Full] [ι.Faithful] [ι.Additive] [ι.Linear k] [ι.CommShift ℤ]
    {A : 𝒞} (h : IsExceptional k (ι.obj A)) : IsExceptional k A := by
  refine ⟨?_, fun n hn => (extEquiv_of_fullyFaithful (k := k) ι A A n).toEquiv.subsingleton_congr.mpr (h.2 n hn)⟩
  let e0 : (A ⟶ A) ≃ₗ[k] (ι.obj A ⟶ ι.obj A) :=
    { toFun := ι.map, invFun := ι.preimage
      left_inv := fun f => ι.preimage_map f
      right_inv := fun g => ι.map_preimage g
      map_add' := fun f g => ι.map_add
      map_smul' := fun r f => ι.map_smul r f }
  exact ⟨e0.trans h.1.some⟩

/-- `IsExceptional` transfers along an exact `k`-linear equivalence `Φ : 𝒞 ≌ 𝒞`. -/
lemma isExceptional_of_equiv_cat {𝒞 : Type*} [Category 𝒞]
    [HasZeroObject 𝒞] [HasShift 𝒞 ℤ] [Preadditive 𝒞] [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive]
    [Pretriangulated 𝒞] [Linear k 𝒞]
    (Φ : 𝒞 ≌ 𝒞) [Φ.functor.Additive] [Φ.functor.Linear k] [Φ.functor.CommShift ℤ]
    {A : 𝒞} (h : IsExceptional k A) : IsExceptional k (Φ.functor.obj A) := by
  refine ⟨?_, fun n hn => (extEquiv_of_equiv (k := k) Φ A A n).symm.toEquiv.subsingleton_congr.mpr (h.2 n hn)⟩
  let e0 : (Φ.functor.obj A ⟶ Φ.functor.obj A) ≃ₗ[k] (A ⟶ A) :=
    { toFun := Φ.functor.preimage, invFun := Φ.functor.map
      left_inv := fun f => Φ.functor.map_preimage f
      right_inv := fun g => Φ.functor.preimage_map g
      map_add' := fun f g => Φ.functor.map_injective (by simp)
      map_smul' := fun r f => Φ.functor.map_injective (by simp) }
  exact ⟨e0.trans h.1.some⟩

/-- Restrict any `RightAdmissibleData U_X` (with `U_X ≤ ℛ`) from `D^b(X)` to `ℛ.FullSubcategory`! -/
def rightAdmissible_restrict_R
    {U_X : ObjectProperty (BoundedCoherentDerived D.X.X)}
    [U_X.IsTriangulated] [U_X.IsClosedUnderIsomorphisms]
    (hUX : RightAdmissibleData U_X)
    (hUleR : U_X ≤ R_def D hCore T)
    {U_R : ObjectProperty (R_def D hCore T).FullSubcategory}
    [HasZeroObject (R_def D hCore T).FullSubcategory]
    [HasShift (R_def D hCore T).FullSubcategory ℤ]
    [Preadditive (R_def D hCore T).FullSubcategory]
    [∀ n : ℤ, (shiftFunctor (R_def D hCore T).FullSubcategory n).Additive]
    [Pretriangulated (R_def D hCore T).FullSubcategory]
    [U_R.IsTriangulated] [U_R.IsClosedUnderIsomorphisms]
    (hEquiv : ∀ A : (R_def D hCore T).FullSubcategory, U_R A ↔ U_X A.obj) :
    RightAdmissibleData U_R :=
  let R := R_def D hCore T
  let rightAdj : R.FullSubcategory ⥤ U_R.FullSubcategory :=
    { obj := fun A => ⟨⟨(hUX.rightAdj.obj A.obj).obj, hUleR _ (hUX.rightAdj.obj A.obj).property⟩,
        (hEquiv _).mpr (hUX.rightAdj.obj A.obj).property⟩
      map := fun f => ⟨⟨(hUX.rightAdj.map f.hom).hom⟩⟩
      map_id := fun A =>
        U_R.ι.map_injective (R.ι.map_injective (congrArg (fun φ => φ.hom) (hUX.rightAdj.map_id A.obj)))
      map_comp := fun f g =>
        U_R.ι.map_injective (R.ι.map_injective (congrArg (fun φ => φ.hom) (hUX.rightAdj.map_comp f.hom g.hom))) }
  { rightAdj := rightAdj
    adj := Adjunction.mkOfHomEquiv
      { homEquiv := fun X Y =>
          { toFun := fun f => ⟨⟨(hUX.adj.homEquiv ⟨X.obj.obj, (hEquiv X.obj).mp X.property⟩ Y.obj f.hom).hom⟩⟩
            invFun := fun g => ⟨(hUX.adj.homEquiv ⟨X.obj.obj, (hEquiv X.obj).mp X.property⟩ Y.obj).symm ⟨g.hom.hom⟩⟩
            left_inv := fun f =>
              R.ι.map_injective
                ((hUX.adj.homEquiv ⟨X.obj.obj, (hEquiv X.obj).mp X.property⟩ Y.obj).left_inv f.hom)
            right_inv := fun g =>
              U_R.ι.map_injective (R.ι.map_injective
                (congrArg (fun φ => φ.hom) ((hUX.adj.homEquiv ⟨X.obj.obj, (hEquiv X.obj).mp X.property⟩ Y.obj).right_inv ⟨g.hom.hom⟩))) }
        homEquiv_naturality_left_symm := fun {X' X Y} f g =>
          R.ι.map_injective
            (hUX.adj.homEquiv_naturality_left_symm (⟨f.hom.hom⟩ : (⟨X'.obj.obj, _⟩ : U_X.FullSubcategory) ⟶ ⟨X.obj.obj, _⟩) ⟨g.hom.hom⟩)
        homEquiv_naturality_right := fun {X Y Y'} f g =>
          U_R.ι.map_injective (R.ι.map_injective
            (congrArg (fun φ => φ.hom) (hUX.adj.homEquiv_naturality_right (X := ⟨X.obj.obj, (hEquiv X.obj).mp X.property⟩) f.hom g.hom))) } }

/-! ### 1. Lemma 5.1: Direct Residual Embeddings `E, F ∈ ℛ` & Mutual Orthogonality -/

/-- **Lemma 5.1 (Section 5.1 of the paper):**
`E = 𝒮^{3ω₁}(-1)` and `F = 𝒮^{3ω₆}(-1)` lie directly in `ℛ = 𝒩^⊥` and are mutually orthogonal. -/
theorem lemma_5_1_direct_residual (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar) :
    let S3w1_obj := pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1
    let S3w6_obj := pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6
    let E := T.inverse.obj S3w1_obj
    let F := T.inverse.obj S3w6_obj
    R_def D hCore T E ∧ R_def D hCore T F ∧ ExtVanish E F ∧ ExtVanish F E := by
  intro S3w1_obj S3w6_obj E F
  have hE_eq : E = namedObj D hCore P.cohAll T (.S1 3, -1) := by
    simp [E, S3w1_obj, namedObj, irredObj, twistByInt_neg_one]
  have hF_eq : F = namedObj D hCore P.cohAll T (.S6 3, -1) := by
    simp [F, S3w6_obj, namedObj, irredObj, twistByInt_neg_one]
  have h51 := lemma_5_1_bbw_proof
  have h51T := lemma_5_1_fromGrT
  have hGenOrth : ∀ (t : Fin 11) (p : Fin 6),
      ExtVanish (Nat.iterate T.functor.obj t.1 (B0_def D hCore p)) E ∧
      ExtVanish (Nat.iterate T.functor.obj t.1 (B0_def D hCore p)) F := by
    intro t p
    have hEq := blockB0_tw_eq_namedObj D hCore T sigmaStar P t.1 p
    rw [hEq, hE_eq, hF_eq]
    fin_cases p
    · exact ⟨P.bbw_irr_ext_vanish _ _ (h51.1 t .O (by simp)).1,
             P.bbw_irr_ext_vanish _ _ (h51.1 t .O (by simp)).2⟩
    · -- `T̃(t) → E` and `T̃(t) → F` via `lemma_5_1_fromGrT`!
      have hDomE : IsLP2Dominant (Combinatorics.mk 3 (-1) 0 0 0 0) :=
        isLP2Dominant_mk 3 (-1) 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
      have hDomF : IsLP2Dominant (Combinatorics.mk 0 (-1) 0 0 0 3) :=
        isLP2Dominant_mk 0 (-1) 0 0 0 3 (by omega) (by omega) (by omega) (by omega) (by omega)
      rcases namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.S1 3, -1)
        (Combinatorics.mk 3 (-1) 0 0 0 0) rfl hDomE with ⟨eE⟩
      rcases namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.S6 3, -1)
        (Combinatorics.mk 0 (-1) 0 0 0 3) rfl hDomF with ⟨eF⟩
      have hGrE : extProfile (fromGrT (Combinatorics.mk 3 (-1) 0 0 0 0) (t.1 : ℤ)) = some [] :=
        (h51T t).1
      have hGrF : extProfile (fromGrT (Combinatorics.mk 0 (-1) 0 0 0 3) (t.1 : ℤ)) = some [] :=
        (h51T t).2
      exact ⟨extVanish_of_iso_right eE.symm
               (extVanish_Ttilde_irred_of_fromGrT D hCore T sigmaStar P hGeom _ hDomE (t.1 : ℤ) hGrE),
             extVanish_of_iso_right eF.symm
               (extVanish_Ttilde_irred_of_fromGrT D hCore T sigmaStar P hGeom _ hDomF (t.1 : ℤ) hGrF)⟩
    · exact ⟨P.bbw_irr_ext_vanish _ _ (h51.1 t (.S1 1) (by simp)).1,
             P.bbw_irr_ext_vanish _ _ (h51.1 t (.S1 1) (by simp)).2⟩
    · exact ⟨P.bbw_irr_ext_vanish _ _ (h51.1 t (.S6 1) (by simp)).1,
             P.bbw_irr_ext_vanish _ _ (h51.1 t (.S6 1) (by simp)).2⟩
    · exact ⟨P.bbw_irr_ext_vanish _ _ (h51.1 t (.S1 2) (by simp)).1,
             P.bbw_irr_ext_vanish _ _ (h51.1 t (.S1 2) (by simp)).2⟩
    · exact ⟨P.bbw_irr_ext_vanish _ _ (h51.1 t (.S6 2) (by simp)).1,
             P.bbw_irr_ext_vanish _ _ (h51.1 t (.S6 2) (by simp)).2⟩
  have hE_mem : R_def D hCore T E := by
    intro Y f hY
    have hV : ExtVanish Y E :=
      ((triangulatedSpan_le_iff (T := leftOrthAllShifts E)).mpr
        (by rintro _ ⟨t, p, rfl⟩; exact (hGenOrth t p).1)) Y hY
    have h0 : f ≫ (shiftFunctorZero _ ℤ).inv.app E = 0 :=
      ((extVanish_iff_forall_eq_zero.mp hV) 0 (f ≫ (shiftFunctorZero _ ℤ).inv.app E)).trans (zero_eq_zero_hom D)
    have h1 := congrArg (· ≫ (shiftFunctorZero _ ℤ).hom.app E) h0
    rw [Category.assoc, Iso.inv_hom_id_app] at h1
    dsimp only [Functor.id_obj] at h1
    rw [Category.comp_id, Limits.zero_comp] at h1
    exact h1.trans (zero_eq_zero_hom D)
  have hF_mem : R_def D hCore T F := by
    intro Y f hY
    have hV : ExtVanish Y F :=
      ((triangulatedSpan_le_iff (T := leftOrthAllShifts F)).mpr
        (by rintro _ ⟨t, p, rfl⟩; exact (hGenOrth t p).2)) Y hY
    have h0 : f ≫ (shiftFunctorZero _ ℤ).inv.app F = 0 :=
      ((extVanish_iff_forall_eq_zero.mp hV) 0 (f ≫ (shiftFunctorZero _ ℤ).inv.app F)).trans (zero_eq_zero_hom D)
    have h1 := congrArg (· ≫ (shiftFunctorZero _ ℤ).hom.app F) h0
    rw [Category.assoc, Iso.inv_hom_id_app] at h1
    dsimp only [Functor.id_obj] at h1
    rw [Category.comp_id, Limits.zero_comp] at h1
    exact h1.trans (zero_eq_zero_hom D)
  have hEF : ExtVanish E F := by rw [hE_eq, hF_eq]; exact P.bbw_irr_ext_vanish _ _ h51.2.1
  have hFE : ExtVanish F E := by rw [hE_eq, hF_eq]; exact P.bbw_irr_ext_vanish _ _ h51.2.2
  exact ⟨hE_mem, hF_mem, hEF, hFE⟩

/-! ### 2. Lemma 5.2: Powers of `τ_ℛ` (`0 ≤ m ≤ 11`) & Serre Functor Identity `𝕊_ℛ⁻¹ ≅ τ_ℛ^{11}[-21]` -/

/-- **Lemma 5.2(1) (the paper eq. `(5.2)`):**
For every `A ∈ ℛ` and `0 ≤ m ≤ 11`, `(τ_ℛ^m A).obj ≅ L_𝒩(T^m A.obj)`!
Proved by induction on `m ≤ 11` using Verdier's octahedral property (`[Ver96]`) + uniqueness of
left mutation (`leftMutationObj_iso_of_distTriangle`). -/
theorem lemma_5_2_tauR_powers
    (hN : RightAdmissibleData (N_def D hCore T))
    (hB0 : RightAdmissibleData (triangulatedSpan (fun Y => ∃ i : Fin 6, Y = B0_def D hCore i)))
    [HasZeroObject (R_def D hCore T).FullSubcategory]
    [HasShift (R_def D hCore T).FullSubcategory ℤ]
    [Preadditive (R_def D hCore T).FullSubcategory]
    [∀ n : ℤ, (shiftFunctor (R_def D hCore T).FullSubcategory n).Additive]
    [Pretriangulated (R_def D hCore T).FullSubcategory]
    [Linear k (R_def D hCore T).FullSubcategory]
    (tauR : (R_def D hCore T).FullSubcategory ≌ (R_def D hCore T).FullSubcategory)
    (hOct : IsTriangulated (BoundedCoherentDerived D.X.X))
    (hTauR : ∀ A : (R_def D hCore T).FullSubcategory,
      Nonempty ((tauR.functor.obj A).obj ≅ inducedPolarizationObj T hB0 A.obj))
    (A : (R_def D hCore T).FullSubcategory) (m : ℕ) (hm : m ≤ 11) :
    Nonempty (((functorPow tauR.functor m).obj A).obj ≅
      leftMutationObj hN (Nat.iterate T.functor.obj m A.obj)) := by
  letI := hOct
  let N_lt : ℕ → ObjectProperty (BoundedCoherentDerived D.X.X) := fun r =>
    triangulatedSpan (fun Y => ∃ (t : Fin 11) (i : Fin 6), t.1 < r ∧ Y = Nat.iterate T.functor.obj t.1 (B0_def D hCore i))
  have hNlt_le : ∀ r : ℕ, N_lt r ≤ N_def D hCore T := fun r =>
    (triangulatedSpan_le_iff (T := N_def D hCore T)).mpr fun _ ⟨t, i, _, h⟩ =>
      h ▸ le_triangulatedSpan _ _ ⟨t, i, rfl⟩
  -- Inductively construct `tri : N_m → T^m(A.obj) → (τ_ℛ^m A).obj → N_m[1]` with `N_m ∈ N_lt m`!
  have hInd : ∀ (r : ℕ), r ≤ 11 →
      ∃ (tri : Triangle (BoundedCoherentDerived D.X.X)),
        tri ∈ distTriang (BoundedCoherentDerived D.X.X) ∧
        N_lt r tri.obj₁ ∧
        tri.obj₂ = Nat.iterate T.functor.obj r A.obj ∧
        tri.obj₃ = ((functorPow tauR.functor r).obj A).obj := by
    intro r
    induction r with
    | zero =>
      intro _
      let tri0 : Triangle (BoundedCoherentDerived D.X.X) :=
        Triangle.mk (0 : 0 ⟶ A.obj) (𝟙 A.obj) (0 : A.obj ⟶ (0 : BoundedCoherentDerived D.X.X)⟦(1 : ℤ)⟧)
      let triC0 := (@contractibleTriangle (BoundedCoherentDerived D.X.X) _ _ _ Preadditive.preadditiveHasZeroMorphisms A.obj).invRotate
      have hzSh : IsZero ((0 : BoundedCoherentDerived D.X.X)⟦(-1 : ℤ)⟧) :=
        (shiftFunctor (BoundedCoherentDerived D.X.X) (-1 : ℤ)).map_isZero (isZero_zero _)
      have hIso : tri0 ≅ triC0 :=
        Triangle.isoMk tri0 triC0
          ((isZero_zero _).iso hzSh) (Iso.refl _) (Iso.refl _)
          ((isZero_zero _).eq_of_src _ _)
          (by dsimp [tri0, triC0, contractibleTriangle, Triangle.invRotate])
          (by exact (Functor.map_isZero _ hzSh).eq_of_tgt _ _)
      have hDist0 : tri0 ∈ distTriang (BoundedCoherentDerived D.X.X) :=
        isomorphic_distinguished _ (inv_rot_of_distTriang _ (contractible_distinguished A.obj)) tri0 hIso
      exact ⟨tri0, hDist0, (N_lt 0).prop_of_isZero (isZero_zero _), rfl, rfl⟩
    | succ r ihr =>
      intro hr11
      obtain ⟨tri, hTri, hN1, hObj2, hObj3⟩ := ihr (by omega)
      -- Step 1: Apply exact functor `T.functor` to `tri`
      let Ttri := T.functor.mapTriangle.obj tri
      have hTTri : Ttri ∈ distTriang (BoundedCoherentDerived D.X.X) := T.functor.map_distinguished tri hTri
      have hTN1 : N_lt (r + 1) Ttri.obj₁ := by
        haveI := preimageProp_isClosedUnderIsomorphisms T.functor (N_lt (r + 1))
        haveI := preimageProp_isTriangulated T.functor (N_lt (r + 1))
        refine ((triangulatedSpan_le_iff (T := preimageProp T.functor (N_lt (r + 1)))).mpr ?_) tri.obj₁ hN1
        rintro _ ⟨t, i, htr, rfl⟩
        change N_lt (r + 1) (T.functor.obj (Nat.iterate T.functor.obj t.1 (B0_def D hCore i)))
        rw [← Function.iterate_succ_apply' T.functor.obj t.1]
        exact le_triangulatedSpan _ _ ⟨⟨t.1 + 1, by omega⟩, i, by dsimp; omega, rfl⟩
      -- Step 2: Left-mutation triangle of `Ttri.obj₃ = T((τ_ℛ^r A).obj)` across `B0Span`!
      set Ar := (functorPow tauR.functor r).obj A
      set TL := leftMutationTriangle hB0 (T.functor.obj Ar.obj)
      have hTL : TL ∈ distTriang (BoundedCoherentDerived D.X.X) :=
        leftMutationTriangle_distinguished hB0 (T.functor.obj Ar.obj)
      have hB0_in_Nlt : N_lt (r + 1) TL.obj₁ :=
        ((triangulatedSpan_le_iff (T := N_lt (r + 1))).mpr fun _ ⟨i, h⟩ =>
          h ▸ le_triangulatedSpan _ _ ⟨⟨0, by omega⟩, i, by dsimp; omega, rfl⟩) _ (hB0.rightAdj.obj _).property
      -- Step 3: Octahedral property on `u₁₂ : T^{r+1}(A.obj) ⟶ T(Ar.obj)` and `u₂₃ : T(Ar.obj) ⟶ L_{B0}(T(Ar.obj))`!
      let eObj2 : Ttri.obj₂ ≅ Nat.iterate T.functor.obj (r + 1) A.obj :=
        eqToIso (by change T.functor.obj tri.obj₂ = _; rw [hObj2, ← Function.iterate_succ_apply' T.functor.obj r A.obj])
      let eObj3 : Ttri.obj₃ ≅ T.functor.obj Ar.obj := eqToIso (by change T.functor.obj tri.obj₃ = _; rw [hObj3])
      let u₁₂ : Nat.iterate T.functor.obj (r + 1) A.obj ⟶ T.functor.obj Ar.obj :=
        eObj2.inv ≫ Ttri.mor₂ ≫ eObj3.hom
      let u₂₃ : T.functor.obj Ar.obj ⟶ TL.obj₃ := TL.mor₂
      let u₁₃ := u₁₂ ≫ u₂₃
      -- Distinguished triangle for `u₁₂`: rotate `Ttri` (cone = `Ttri.obj₁⟦1⟧`)
      let tri12 : Triangle (BoundedCoherentDerived D.X.X) :=
        Triangle.mk u₁₂ (eObj3.inv ≫ Ttri.mor₃)
          (-(Ttri.mor₁⟦(1 : ℤ)⟧' ≫ (shiftFunctor _ (1 : ℤ)).map eObj2.hom))
      have hIso12 : Ttri.rotate ≅ tri12 :=
        Triangle.isoMk Ttri.rotate tri12 eObj2 eObj3 (Iso.refl _)
          (by change Ttri.mor₂ ≫ eObj3.hom = eObj2.hom ≫ (eObj2.inv ≫ Ttri.mor₂ ≫ eObj3.hom); rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp])
          (by change Ttri.mor₃ ≫ 𝟙 _ = eObj3.hom ≫ (eObj3.inv ≫ Ttri.mor₃); rw [Category.comp_id, ← Category.assoc, Iso.hom_inv_id, Category.id_comp])
          (by change (-(Ttri.mor₁⟦(1 : ℤ)⟧')) ≫ (shiftFunctor _ (1 : ℤ)).map eObj2.hom = 𝟙 _ ≫ (-(Ttri.mor₁⟦(1 : ℤ)⟧' ≫ (shiftFunctor _ (1 : ℤ)).map eObj2.hom)); rw [Category.id_comp, Preadditive.neg_comp])
      have hTri12 : tri12 ∈ distTriang (BoundedCoherentDerived D.X.X) :=
        isomorphic_distinguished _ (rot_of_distTriang Ttri hTTri) tri12 hIso12.symm
      -- Distinguished triangle for `u₂₃`: rotate `TL` (cone = `TL.obj₁⟦1⟧`)
      have hTri23 : Triangle.mk u₂₃ TL.mor₃ (-(TL.mor₁⟦(1 : ℤ)⟧')) ∈ distTriang (BoundedCoherentDerived D.X.X) :=
        rot_of_distTriang TL hTL
      -- Complete `u₁₃` to a distinguished triangle `tri13` (cone = `Z₁₃`)
      have hDist13 := distinguished_cocone_triangle u₁₃
      let Z₁₃ := hDist13.choose
      let v₁₃ := hDist13.choose_spec.choose
      let w₁₃ := hDist13.choose_spec.choose_spec.choose
      have hTri13 : Triangle.mk u₁₃ v₁₃ w₁₃ ∈ distTriang (BoundedCoherentDerived D.X.X) :=
        hDist13.choose_spec.choose_spec.choose_spec
      -- Octahedron gives a distinguished triangle `Ttri.obj₁⟦1⟧ ⟶ Z₁₃ ⟶ TL.obj₁⟦1⟧`!
      rcases IsTriangulated.octahedron_axiom (rfl : u₁₂ ≫ u₂₃ = u₁₃) hTri12 hTri23 hTri13 with ⟨oct⟩
      have hZ13_in : N_lt (r + 1) Z₁₃ :=
        prop_of_distTriang _ oct.mem ((N_lt (r + 1)).le_shift 1 _ hTN1) ((N_lt (r + 1)).le_shift 1 _ hB0_in_Nlt)
      -- Rotate `tri13` inversely: `Z₁₃⟦-1⟧ ⟶ T^{r+1}(A.obj) ⟶ TL.obj₃`, then replace `TL.obj₃` by `(τ_ℛ^{r+1} A).obj`!
      rcases hTauR Ar with ⟨eTau⟩
      let triInv := (Triangle.mk u₁₃ v₁₃ w₁₃).invRotate
      have hTriInv : triInv ∈ distTriang (BoundedCoherentDerived D.X.X) :=
        inv_rot_of_distTriang _ hTri13
      let triFinal : Triangle (BoundedCoherentDerived D.X.X) :=
        Triangle.mk triInv.mor₁ (triInv.mor₂ ≫ eTau.inv) (eTau.hom ≫ triInv.mor₃)
      have hIsoF : triInv ≅ triFinal :=
        Triangle.isoMk triInv triFinal (Iso.refl _) (Iso.refl _) eTau.symm
          (by dsimp [triFinal]; simp) (by dsimp [triFinal]; simp)
          (by change triInv.mor₃ ≫ (shiftFunctor _ (1 : ℤ)).map (𝟙 _) = eTau.inv ≫ eTau.hom ≫ triInv.mor₃; rw [(shiftFunctor _ (1 : ℤ)).map_id, Category.comp_id, ← Category.assoc eTau.inv eTau.hom triInv.mor₃, Iso.inv_hom_id]; exact (Category.id_comp triInv.mor₃).symm)
      have hTriFinal : triFinal ∈ distTriang (BoundedCoherentDerived D.X.X) :=
        isomorphic_distinguished triInv hTriInv triFinal hIsoF.symm
      exact ⟨triFinal, hTriFinal, (N_lt (r + 1)).le_shift (-1) _ hZ13_in, rfl, rfl⟩
  obtain ⟨tri, hTri, hN1, hObj2, hObj3⟩ := hInd m hm
  have hR3 : @ObjectProperty.rightOrthogonal _ _ Preadditive.preadditiveHasZeroMorphisms (N_def D hCore T) tri.obj₃ := by
    intro Y f hY
    have hProp : R_def D hCore T tri.obj₃ := hObj3 ▸ ((functorPow tauR.functor m).obj A).property
    exact (hProp f hY).trans (zero_eq_zero_hom D)
  have hIso := leftMutationObj_iso_of_distTriangle hN hTri hObj2 (hNlt_le m _ hN1) hR3
  rwa [hObj3] at hIso

/-- **Theorem 1.2(1) Complete (the paper Lemma 5.1 + Lemma 5.2(1)):**
`E, F ∈ ℛ`, mutually orthogonal, and `τ_ℛ^m(E) ≅ L_𝒩(𝒮^{3ω₁}(m-1))`,
`τ_ℛ^m(F) ≅ L_𝒩(𝒮^{3ω₆}(m-1))` for all `0 ≤ m ≤ 11`! -/
theorem theorem_1_2_part1
    (hN : RightAdmissibleData (N_def D hCore T))
    (hB0 : RightAdmissibleData (triangulatedSpan (fun Y => ∃ i : Fin 6, Y = B0_def D hCore i)))
    [HasZeroObject (R_def D hCore T).FullSubcategory]
    [HasShift (R_def D hCore T).FullSubcategory ℤ]
    [Preadditive (R_def D hCore T).FullSubcategory]
    [∀ n : ℤ, (shiftFunctor (R_def D hCore T).FullSubcategory n).Additive]
    [Pretriangulated (R_def D hCore T).FullSubcategory]
    [Linear k (R_def D hCore T).FullSubcategory]
    (tauR : (R_def D hCore T).FullSubcategory ≌ (R_def D hCore T).FullSubcategory)
    (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hOct : IsTriangulated (BoundedCoherentDerived D.X.X))
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    (hTauR : ∀ A : (R_def D hCore T).FullSubcategory,
      Nonempty ((tauR.functor.obj A).obj ≅ inducedPolarizationObj T hB0 A.obj)) :
    let S3w1_obj := pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1
    let S3w6_obj := pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6
    let E := T.inverse.obj S3w1_obj
    let F := T.inverse.obj S3w6_obj
    ∃ (hE : R_def D hCore T E) (hF : R_def D hCore T F),
      ExtVanish E F ∧ ExtVanish F E ∧
      ∀ m : ℕ, m ≤ 11 →
        Nonempty (((functorPow tauR.functor m).obj ⟨E, hE⟩).obj ≅
          leftMutationObj hN (twistByInt D T ((m : ℤ) - 1) S3w1_obj)) ∧
        Nonempty (((functorPow tauR.functor m).obj ⟨F, hF⟩).obj ≅
          leftMutationObj hN (twistByInt D T ((m : ℤ) - 1) S3w6_obj)) := by
  intro S3w1_obj S3w6_obj E F
  obtain ⟨hE, hF, hEF, hFE⟩ := lemma_5_1_direct_residual D hCore T sigmaStar P hGeom
  refine ⟨hE, hF, hEF, hFE, fun m hm => ⟨?_, ?_⟩⟩
  · rcases lemma_5_2_tauR_powers D hCore T hN hB0 tauR hOct hTauR ⟨E, hE⟩ m hm with ⟨e1⟩
    have eTw : Nat.iterate T.functor.obj m E ≅ twistByInt D T ((m : ℤ) - 1) S3w1_obj := by
      have h := twistByInt_add_iso D T (m : ℤ) (-1) S3w1_obj
      simpa only [twistByInt_ofNat, twistByInt_neg_one, sub_eq_add_neg] using h
    rcases leftMutationObj_iso_of_iso hN eTw with ⟨e2⟩
    exact ⟨e1 ≪≫ e2⟩
  · rcases lemma_5_2_tauR_powers D hCore T hN hB0 tauR hOct hTauR ⟨F, hF⟩ m hm with ⟨e1⟩
    have eTw : Nat.iterate T.functor.obj m F ≅ twistByInt D T ((m : ℤ) - 1) S3w6_obj := by
      have h := twistByInt_add_iso D T (m : ℤ) (-1) S3w6_obj
      simpa only [twistByInt_ofNat, twistByInt_neg_one, sub_eq_add_neg] using h
    rcases leftMutationObj_iso_of_iso hN eTw with ⟨e2⟩
    exact ⟨e1 ≪≫ e2⟩

/-- **Lemma 5.2(2) (the paper eq. `(5.3)`):**
For EVERY `A ∈ ℛ`, `serreR.equiv.inverse.obj A ≅ ((functorPow tauR.functor 11).obj A)⟦(-21 : ℤ)⟧`!
Proved directly from adjunction `(5.1)` + Serre duality on `X` (`𝕊_X^{-1} = T^{11}[-21]`) + Yoneda! -/
theorem lemma_5_2_serre_inv_obj
    (hN : RightAdmissibleData (N_def D hCore T))
    (hB0 : RightAdmissibleData (triangulatedSpan (fun Y => ∃ i : Fin 6, Y = B0_def D hCore i)))
    [HasZeroObject (R_def D hCore T).FullSubcategory]
    [HasShift (R_def D hCore T).FullSubcategory ℤ]
    [Preadditive (R_def D hCore T).FullSubcategory]
    [∀ n : ℤ, (shiftFunctor (R_def D hCore T).FullSubcategory n).Additive]
    [Pretriangulated (R_def D hCore T).FullSubcategory]
    [Linear k (R_def D hCore T).FullSubcategory]
    [(R_def D hCore T).ι.Additive] [(R_def D hCore T).ι.CommShift ℤ]
    [(R_def D hCore T).ι.IsTriangulated] [(R_def D hCore T).ι.Linear k]
    (tauR : (R_def D hCore T).FullSubcategory ≌ (R_def D hCore T).FullSubcategory)
    (serreR : SerreFunctorData k (R_def D hCore T).FullSubcategory)
    (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hOct : IsTriangulated (BoundedCoherentDerived D.X.X))
    (hTauR : ∀ A : (R_def D hCore T).FullSubcategory,
      Nonempty ((tauR.functor.obj A).obj ≅ inducedPolarizationObj T hB0 A.obj))
    (A : (R_def D hCore T).FullSubcategory) :
    Nonempty (serreR.equiv.inverse.obj A ≅ ((functorPow tauR.functor 11).obj A)⟦(-21 : ℤ)⟧) := by
  let R := R_def D hCore T
  let X1 := serreR.equiv.inverse.obj A
  let X2 := ((functorPow tauR.functor 11).obj A)⟦(-21 : ℤ)⟧
  -- Step 1: `X2.obj ≅ leftMutationObj hN (T^{11}(A.obj)⟦-21⟧)`
  rcases lemma_5_2_tauR_powers D hCore T hN hB0 tauR hOct hTauR A 11 (le_refl 11) with ⟨e11⟩
  have hTri11 := leftMutationTriangle_distinguished hN (Nat.iterate T.functor.obj 11 A.obj)
  have hTriSh := Triangle.shift_distinguished _ hTri11 (-21 : ℤ)
  have hObj1_sh : N_def D hCore T ((Triangle.shiftFunctor _ (-21 : ℤ)).obj
      (leftMutationTriangle hN (Nat.iterate T.functor.obj 11 A.obj))).obj₁ :=
    (N_def D hCore T).le_shift (-21) _ (hN.rightAdj.obj _).property
  have hObj3_sh : R ((Triangle.shiftFunctor _ (-21 : ℤ)).obj
      (leftMutationTriangle hN (Nat.iterate T.functor.obj 11 A.obj))).obj₃ :=
    R.le_shift (-21) _ (leftMutationObj_mem_rightOrthogonal hN _)
  rcases leftMutationObj_iso_of_distTriangle hN hTriSh rfl hObj1_sh hObj3_sh with ⟨eLM_sh⟩
  let eX2 : X2.obj ≅ leftMutationObj hN (Nat.iterate T.functor.obj 11 A.obj⟦(-21 : ℤ)⟧) :=
    (R.ι.commShiftIso (-21 : ℤ)).app ((functorPow tauR.functor 11).obj A) ≪≫
      (shiftFunctor _ (-21 : ℤ)).mapIso e11 ≪≫ eLM_sh
  -- Step 2: Build a natural isomorphism `coyoneda.obj (op X1) ≅ coyoneda.obj (op X2)`!
  obtain ⟨eSerreX, hNatSerreX⟩ := P.serre_X_inv_duality
  let eHom : ∀ B : R.FullSubcategory, (X1 ⟶ B) ≃ (X2 ⟶ B) := fun B =>
    -- (X1 ⟶ B) ≃ (B ⟶ serreR(X1))* ≃ (B ⟶ A)* ≃ (B.obj ⟶ A.obj)* ≃ (T^{11} A.obj[-21] ⟶ B.obj)
    -- ≃ (L_N(T^{11} A.obj[-21]) ⟶ B.obj) ≃ (X2.obj ⟶ B.obj) ≃ (X2 ⟶ B)
    let e1 : (X1 ⟶ B) ≃ₗ[k] Module.Dual k (B ⟶ serreR.equiv.functor.obj X1) := serreR.duality X1 B
    let eCounit := serreR.equiv.counitIso.app A
    let e2 : Module.Dual k (B ⟶ serreR.equiv.functor.obj X1) ≃ₗ[k] Module.Dual k (B.obj ⟶ A.obj) :=
      { toFun := fun φ =>
          { toFun := fun g => φ (R.ι.preimage g ≫ eCounit.inv)
            map_add' := fun g₁ g₂ => by
              have hpre : R.ι.preimage (g₁ + g₂) = R.ι.preimage g₁ + R.ι.preimage g₂ :=
                R.ι.map_injective (by rw [Functor.map_add, R.ι.map_preimage, R.ι.map_preimage, R.ι.map_preimage])
              rw [hpre, Preadditive.add_comp, map_add]
            map_smul' := fun r g => by
              have hpre : R.ι.preimage (r • g) = r • R.ι.preimage g :=
                R.ι.map_injective (by rw [Functor.map_smul, R.ι.map_preimage, R.ι.map_preimage])
              rw [hpre, Linear.smul_comp, map_smul]; rfl }
        invFun := fun ψ =>
          { toFun := fun g => ψ (R.ι.map (g ≫ eCounit.hom))
            map_add' := fun g₁ g₂ => by rw [Preadditive.add_comp, Functor.map_add, map_add]
            map_smul' := fun r g => by rw [Linear.smul_comp, Functor.map_smul, map_smul]; rfl }
        left_inv := fun φ => LinearMap.ext fun g => by
          show φ (R.ι.preimage (R.ι.map (g ≫ eCounit.hom)) ≫ eCounit.inv) = φ g
          rw [R.ι.preimage_map, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        right_inv := fun ψ => LinearMap.ext fun g => by
          show ψ (R.ι.map ((R.ι.preimage g ≫ eCounit.inv) ≫ eCounit.hom)) = ψ g
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, R.ι.map_preimage]
        map_add' := fun _ _ => LinearMap.ext fun _ => rfl
        map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
    let e3 : Module.Dual k (B.obj ⟶ A.obj) ≃ₗ[k]
        (Nat.iterate T.functor.obj 11 A.obj⟦(-21 : ℤ)⟧ ⟶ B.obj) := (eSerreX A.obj B.obj).symm
    let e4 : (Nat.iterate T.functor.obj 11 A.obj⟦(-21 : ℤ)⟧ ⟶ B.obj) ≃ₗ[k]
        (leftMutationObj hN (Nat.iterate T.functor.obj 11 A.obj⟦(-21 : ℤ)⟧) ⟶ B.obj) :=
      (leftMutationObj_homEquiv k hN _ B.property).symm
    let e5 : (leftMutationObj hN (Nat.iterate T.functor.obj 11 A.obj⟦(-21 : ℤ)⟧) ⟶ B.obj) ≃ₗ[k]
        (X2 ⟶ B) :=
      { toFun := fun h => R.ι.preimage (eX2.hom ≫ h)
        invFun := fun f => eX2.inv ≫ R.ι.map f
        left_inv := fun h => by
          dsimp only
          rw [R.ι.map_preimage, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        right_inv := fun f => by
          dsimp only
          apply R.ι.map_injective
          rw [R.ι.map_preimage, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        map_add' := fun h₁ h₂ => R.ι.map_injective (by
          rw [Functor.map_add, R.ι.map_preimage, R.ι.map_preimage, R.ι.map_preimage, Preadditive.comp_add])
        map_smul' := fun r h => R.ι.map_injective (by
          dsimp only [RingHom.id_apply]
          rw [Functor.map_smul, R.ι.map_preimage, R.ι.map_preimage, Linear.comp_smul]) }
    (((e1.trans e2).trans e3).trans e4).trans e5 |>.toEquiv
  -- Verify naturality in `B`!
  have hNat : ∀ {B B' : R.FullSubcategory} (v : B ⟶ B') (f : X1 ⟶ B),
      eHom B' (f ≫ v) = eHom B f ≫ v := by
    intro B B' v f
    apply R.ι.map_injective
    rw [Functor.map_comp]
    -- Show equality after precomposing with `eX2.inv` and `(leftMutationTriangle hN _).mor₂` and applying `eSerreX`!
    apply (cancel_epi eX2.inv).mp
    dsimp only [eHom, LinearEquiv.coe_toEquiv, LinearEquiv.trans_apply]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, R.ι.map_preimage,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    apply (leftMutationObj_homEquiv k hN _ B'.property).injective
    rw [LinearEquiv.apply_symm_apply]
    change _ = (leftMutationTriangle hN _).mor₂ ≫ _ ≫ R.ι.map v
    rw [← Category.assoc]
    have hLM : ∀ φ, (leftMutationTriangle hN (Nat.iterate T.functor.obj 11 A.obj⟦(-21 : ℤ)⟧)).mor₂ ≫
        (leftMutationObj_homEquiv k hN _ B.property).symm φ = φ :=
      fun φ => (leftMutationObj_homEquiv k hN _ B.property).apply_symm_apply φ
    rw [hLM]
    apply (eSerreX A.obj B'.obj).injective
    rw [LinearEquiv.apply_symm_apply]
    ext g
    refine Eq.trans ?_ (hNatSerreX (R.ι.map v) _ g).symm
    dsimp only [ObjectProperty.ι_obj]
    rw [LinearEquiv.apply_symm_apply]
    -- Both sides reduce to `serreR.natural_right v f _`!
    have hPreComp : R.ι.preimage (R.ι.map v ≫ g) = v ≫ R.ι.preimage g :=
      R.ι.map_injective (by rw [Functor.map_comp, R.ι.map_preimage, R.ι.map_preimage])
    change serreR.duality X1 B' (f ≫ v) (R.ι.preimage g ≫ (serreR.equiv.counitIso.app A).inv) =
      serreR.duality X1 B f (R.ι.preimage (R.ι.map v ≫ g) ≫ (serreR.equiv.counitIso.app A).inv)
    rw [hPreComp, Category.assoc]
    exact serreR.natural_right v f (R.ι.preimage g ≫ (serreR.equiv.counitIso.app A).inv)
  let natIso : coyoneda.obj (Opposite.op X1) ≅ coyoneda.obj (Opposite.op X2) :=
    NatIso.ofComponents (fun B => Equiv.toIso (eHom B)) fun {B B'} v => by
      ext f; exact hNat v f
  exact ⟨((CategoryTheory.Coyoneda.fullyFaithful (C := R.FullSubcategory)).preimageIso natIso).unop.symm⟩

/-! ### 3. Equation (5.4): Full 6-Object Exceptional Collection `𝒞₆ = (F₂, F₃, E₁, F₄, E₂, E₃)` -/

/-- **Equation (5.4) (Section 5.1 of the paper):**
`𝒞₆ = (τ_ℛ² F, τ_ℛ³ F, τ_ℛ E, τ_ℛ⁴ F, τ_ℛ² E, τ_ℛ³ E)` is a FULL 6-object exceptional
collection in `ℛ = 𝒩^⊥`, proved directly from `theorem_1_1_part2` (`𝒞₁` fullness)! -/
theorem eq_5_4_C6_full_exceptional
    (hN : RightAdmissibleData (N_def D hCore T))
    (hB0 : RightAdmissibleData (triangulatedSpan (fun Y => ∃ i : Fin 6, Y = B0_def D hCore i)))
    [HasZeroObject (R_def D hCore T).FullSubcategory]
    [HasShift (R_def D hCore T).FullSubcategory ℤ]
    [Preadditive (R_def D hCore T).FullSubcategory]
    [∀ n : ℤ, (shiftFunctor (R_def D hCore T).FullSubcategory n).Additive]
    [Pretriangulated (R_def D hCore T).FullSubcategory]
    [Linear k (R_def D hCore T).FullSubcategory]
    [(R_def D hCore T).ι.Additive] [(R_def D hCore T).ι.CommShift ℤ]
    [(R_def D hCore T).ι.IsTriangulated] [(R_def D hCore T).ι.Linear k]
    (tauR : (R_def D hCore T).FullSubcategory ≌ (R_def D hCore T).FullSubcategory)
    [tauR.functor.Additive] [tauR.functor.CommShift ℤ] [tauR.functor.IsTriangulated] [tauR.functor.Linear k]
    (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hOct : IsTriangulated (BoundedCoherentDerived D.X.X))
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    (hTauR : ∀ A : (R_def D hCore T).FullSubcategory,
      Nonempty ((tauR.functor.obj A).obj ≅ inducedPolarizationObj T hB0 A.obj))
    (hE : R_def D hCore T (T.inverse.obj (pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1)))
    (hF : R_def D hCore T (T.inverse.obj (pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6))) :
    let S3w1_obj := pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1
    let S3w6_obj := pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6
    let ER : (R_def D hCore T).FullSubcategory := ⟨T.inverse.obj S3w1_obj, hE⟩
    let FR : (R_def D hCore T).FullSubcategory := ⟨T.inverse.obj S3w6_obj, hF⟩
    let C6 : Fin 6 → (R_def D hCore T).FullSubcategory :=
      ![ (functorPow tauR.functor 2).obj FR,
         (functorPow tauR.functor 3).obj FR,
         (functorPow tauR.functor 1).obj ER,
         (functorPow tauR.functor 4).obj FR,
         (functorPow tauR.functor 2).obj ER,
         (functorPow tauR.functor 3).obj ER ]
    IsFullExceptionalCollection k C6 := by
  intro S3w1_obj S3w6_obj ER FR C6
  let R := R_def D hCore T
  let N := N_def D hCore T
  let O_obj := pureCohObj (structureSheaf D.X.X) hCore.cohO
  let Ttilde_obj := pureCohObj D.tildeTangent hCore.cohTtilde
  let Sw1_obj := pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1
  let Sw6_obj := pureCohObj (D.S_bundle (1 • fundWeight 5) (isLP2Dominant_nsmul_omega6 1)) hCore.cohSw6
  let S2w1_obj := pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1
  let S2w6_obj := pureCohObj (D.S_bundle (2 • fundWeight 5) (isLP2Dominant_nsmul_omega6 2)) hCore.cohS2w6
  let C1_col := collectionC1 D T O_obj Ttilde_obj Sw1_obj Sw6_obj S2w1_obj S2w6_obj S3w1_obj S3w6_obj
  have hC1_full : IsFullExceptionalCollection k C1_col :=
    (theorem_1_1_part2 D hCore T sigmaStar P hGeom).1
  -- Step 1: Identify each `C6 i` with `L_𝒩(C1_col (C1ExtraPos i))`!
  have hC6_iso_LM : ∀ i : Fin 6,
      Nonempty ((C6 i).obj ≅ leftMutationObj hN (C1_col (C1ExtraPos i))) := by
    intro i
    have hC1_eq := collectionC1_eq_namedObj D hCore T sigmaStar P (C1ExtraPos i)
    have hExtra := C1ExtraPos_spec.2 i
    dsimp only [C1_col]
    rw [hC1_eq, hExtra]
    fin_cases i
    · rcases lemma_5_2_tauR_powers D hCore T hN hB0 tauR hOct hTauR FR 2 (by omega) with ⟨e1⟩
      have eTw : Nat.iterate T.functor.obj 2 FR.obj ≅ namedObj D hCore P.cohAll T (.S6 3, 1) := by
        have h := twistByInt_add_iso D T ((2 : ℕ) : ℤ) (-1) S3w6_obj
        have hadd : ((2 : ℕ) : ℤ) + (-1) = 1 := by omega
        rw [hadd] at h
        simpa only [FR, S3w6_obj, namedObj, irredObj, twistByInt_ofNat, twistByInt_neg_one] using h
      rcases leftMutationObj_iso_of_iso hN eTw with ⟨e2⟩
      exact ⟨e1 ≪≫ e2⟩
    · rcases lemma_5_2_tauR_powers D hCore T hN hB0 tauR hOct hTauR FR 3 (by omega) with ⟨e1⟩
      have eTw : Nat.iterate T.functor.obj 3 FR.obj ≅ namedObj D hCore P.cohAll T (.S6 3, 2) := by
        have h := twistByInt_add_iso D T ((3 : ℕ) : ℤ) (-1) S3w6_obj
        have hadd : ((3 : ℕ) : ℤ) + (-1) = 2 := by omega
        rw [hadd] at h
        simpa only [FR, S3w6_obj, namedObj, irredObj, twistByInt_ofNat, twistByInt_neg_one] using h
      rcases leftMutationObj_iso_of_iso hN eTw with ⟨e2⟩
      exact ⟨e1 ≪≫ e2⟩
    · rcases lemma_5_2_tauR_powers D hCore T hN hB0 tauR hOct hTauR ER 1 (by omega) with ⟨e1⟩
      have eTw : Nat.iterate T.functor.obj 1 ER.obj ≅ namedObj D hCore P.cohAll T (.S1 3, 0) := by
        have h := twistByInt_add_iso D T ((1 : ℕ) : ℤ) (-1) S3w1_obj
        have hadd : ((1 : ℕ) : ℤ) + (-1) = 0 := by omega
        rw [hadd] at h
        simpa only [ER, S3w1_obj, namedObj, irredObj, twistByInt_ofNat, twistByInt_neg_one] using h
      rcases leftMutationObj_iso_of_iso hN eTw with ⟨e2⟩
      exact ⟨e1 ≪≫ e2⟩
    · rcases lemma_5_2_tauR_powers D hCore T hN hB0 tauR hOct hTauR FR 4 (by omega) with ⟨e1⟩
      have eTw : Nat.iterate T.functor.obj 4 FR.obj ≅ namedObj D hCore P.cohAll T (.S6 3, 3) := by
        have h := twistByInt_add_iso D T ((4 : ℕ) : ℤ) (-1) S3w6_obj
        have hadd : ((4 : ℕ) : ℤ) + (-1) = 3 := by omega
        rw [hadd] at h
        simpa only [FR, S3w6_obj, namedObj, irredObj, twistByInt_ofNat, twistByInt_neg_one] using h
      rcases leftMutationObj_iso_of_iso hN eTw with ⟨e2⟩
      exact ⟨e1 ≪≫ e2⟩
    · rcases lemma_5_2_tauR_powers D hCore T hN hB0 tauR hOct hTauR ER 2 (by omega) with ⟨e1⟩
      have eTw : Nat.iterate T.functor.obj 2 ER.obj ≅ namedObj D hCore P.cohAll T (.S1 3, 1) := by
        have h := twistByInt_add_iso D T ((2 : ℕ) : ℤ) (-1) S3w1_obj
        have hadd : ((2 : ℕ) : ℤ) + (-1) = 1 := by omega
        rw [hadd] at h
        simpa only [ER, S3w1_obj, namedObj, irredObj, twistByInt_ofNat, twistByInt_neg_one] using h
      rcases leftMutationObj_iso_of_iso hN eTw with ⟨e2⟩
      exact ⟨e1 ≪≫ e2⟩
    · rcases lemma_5_2_tauR_powers D hCore T hN hB0 tauR hOct hTauR ER 3 (by omega) with ⟨e1⟩
      have eTw : Nat.iterate T.functor.obj 3 ER.obj ≅ namedObj D hCore P.cohAll T (.S1 3, 2) := by
        have h := twistByInt_add_iso D T ((3 : ℕ) : ℤ) (-1) S3w1_obj
        have hadd : ((3 : ℕ) : ℤ) + (-1) = 2 := by omega
        rw [hadd] at h
        simpa only [ER, S3w1_obj, namedObj, irredObj, twistByInt_ofNat, twistByInt_neg_one] using h
      rcases leftMutationObj_iso_of_iso hN eTw with ⟨e2⟩
      exact ⟨e1 ≪≫ e2⟩
  -- Step 2: Every `C6 i` is exceptional (since `ER, FR` are exceptional and `tauR` is an exact `k`-linear equivalence)
  have hER_exc : IsExceptional k ER := by
    apply isExceptional_of_fullyFaithful (k := k) R.ι
    have hE_eq : R.ι.obj ER = namedObj D hCore P.cohAll T (.S1 3, -1) := by
      simp [ER, S3w1_obj, namedObj, irredObj, twistByInt_neg_one]
    rw [hE_eq]; exact P.bbw_irr_exceptional (.S1 3, -1) (Or.inr ⟨3, by omega, by omega, Or.inl rfl⟩)
  have hFR_exc : IsExceptional k FR := by
    apply isExceptional_of_fullyFaithful (k := k) R.ι
    have hF_eq : R.ι.obj FR = namedObj D hCore P.cohAll T (.S6 3, -1) := by
      simp [FR, S3w6_obj, namedObj, irredObj, twistByInt_neg_one]
    rw [hF_eq]; exact P.bbw_irr_exceptional (.S6 3, -1) (Or.inr ⟨3, by omega, by omega, Or.inr rfl⟩)
  have hPowExc : ∀ (n : ℕ) (X : R.FullSubcategory), IsExceptional k X →
      IsExceptional k ((functorPow tauR.functor n).obj X) := by
    intro n X hX
    induction n with
    | zero => exact hX
    | succ n ih => exact isExceptional_of_equiv_cat (k := k) tauR ih
  have hC6_exc_obj : ∀ i : Fin 6, IsExceptional k (C6 i) := by
    intro i; fin_cases i
    · exact hPowExc 2 FR hFR_exc
    · exact hPowExc 3 FR hFR_exc
    · exact hPowExc 1 ER hER_exc
    · exact hPowExc 4 FR hFR_exc
    · exact hPowExc 2 ER hER_exc
    · exact hPowExc 3 ER hER_exc
  -- Step 3: Backward semiorthogonality `Ext^•(C6 j, C6 i) = 0` for `i < j`!
  -- For each `i`, left-mutate `B_i = C1_col (C1ExtraPos i)` across the `N`-prefix `N_before i`
  -- (all indices `< C1ExtraPos i` that belong to `N`): since every `N`-object to the RIGHT of `B_i`
  -- is already left-orthogonal to both `N_before i` and `B_i`, `L_{N_before i}(B_i) ∈ N^⊥`, hence
  -- `L_{N_before i}(B_i) ≅ L_N(B_i) ≅ (C6 i).obj` with fiber in `N_before i`!
  have hC6_semi : ∀ i j : Fin 6, i < j → ∀ n : ℤ, Subsingleton (C6 j ⟶ (C6 i)⟦n⟧) := by
    intro i j hij
    -- Prefix `P_i` of ALL objects in `C1_col` strictly before `C1ExtraPos i` that belong to `N`
    let pos_i := C1ExtraPos i
    let pos_j := C1ExtraPos j
    have hpos_lt : pos_i < pos_j := C1ExtraPos_spec.1 i j hij
    let preIdx : List (Fin 72) :=
      (List.finRange 72).filter (fun m => decide (m < pos_i) && (C1ToN66 m).isSome)
    let preGens : Fin preIdx.length → BoundedCoherentDerived D.X.X :=
      fun idx => C1_col (preIdx[idx.1]'idx.2)
    have hPreStrict : ∀ a b : Fin preIdx.length, a < b → preIdx[a.1]'a.2 < preIdx[b.1]'b.2 := by
      have hSorted : preIdx.Pairwise (· < ·) :=
        List.Pairwise.filter _ (by
          rw [List.pairwise_iff_getElem]
          intro a b ha hb hab
          simp only [List.getElem_finRange, Fin.lt_def]; exact hab)
      intro a b hab
      exact (List.pairwise_iff_getElem.mp hSorted) a.1 b.1 a.2 b.2 hab
    have hPreExc : IsExceptionalCollection k preGens :=
      ⟨fun a => hC1_full.1.1 _, fun a b hab => hC1_full.1.2 _ _ (hPreStrict a b hab)⟩
    rcases P.bondal_rightAdmissible_of_exceptional preGens hPreExc with ⟨hPreAdm⟩
    set PreSpan := triangulatedSpan (fun Y => ∃ a : Fin preIdx.length, Y = preGens a)
    have hPre_le_N : PreSpan ≤ N := by
      refine (triangulatedSpan_le_iff (T := N)).mpr ?_
      rintro _ ⟨a, rfl⟩
      have hMem := List.mem_filter.mp (List.getElem_mem a.2)
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hMem
      rcases hMem.2.2 with ⟨tp, htp⟩
      have hPart := C1_partition_N66_extra.1 (preIdx[a.1]'a.2)
      have hEqObj : C1[(preIdx[a.1]'a.2).1]'(by have := C1_length_eq; omega) =
          (blockB0Kind tp.2, (tp.1.1 : ℤ)) := by
        rcases hPart with ⟨r, hr⟩ | ⟨tp', htp', heq⟩
        · exfalso
          -- `C1ToN66 (C1ExtraPos r) = none`
          have hNone : ∀ r' : Fin 6, C1ToN66 (C1ExtraPos r') = none := by decide
          rw [hr, hNone r] at htp; cases htp
        · rw [htp] at htp'; cases htp'; exact heq
      have hC1_eq := collectionC1_eq_namedObj D hCore T sigmaStar P (preIdx[a.1]'a.2)
      have hB0_eq := blockB0_tw_eq_namedObj D hCore T sigmaStar P tp.1.1 tp.2
      have hBk : blockB0Kind tp.2 = Combinatorics.B0[tp.2.1]'(by rw [B0_length_eq]; exact tp.2.2) := by
        rcases tp with ⟨_, p⟩; fin_cases p <;> rfl
      change N (C1_col (preIdx[a.1]'a.2))
      dsimp only [C1_col]
      rw [hC1_eq, hEqObj, hBk, ← hB0_eq]
      exact le_triangulatedSpan _ _ ⟨tp.1, tp.2, rfl⟩
    -- Mutate `B_i = C1_col pos_i` across `PreSpan`
    set Bi := C1_col pos_i
    set triPre := leftMutationTriangle hPreAdm Bi
    have hTriPre := leftMutationTriangle_distinguished hPreAdm Bi
    have hPreObj1 : PreSpan triPre.obj₁ := (hPreAdm.rightAdj.obj Bi).property
    -- Show `triPre.obj₃ ∈ N^⊥`!
    have hPre3_in_R : @ObjectProperty.rightOrthogonal _ _ Preadditive.preadditiveHasZeroMorphisms N triPre.obj₃ := by
      have hGenN : ∀ (t : Fin 11) (p : Fin 6),
          ExtVanish (Nat.iterate T.functor.obj t.1 (B0_def D hCore p)) triPre.obj₃ := by
        intro t p
        let idxN := N66ToC1 t p
        have hNspec := C1_partition_N66_extra.2 t p
        have hEqN : Nat.iterate T.functor.obj t.1 (B0_def D hCore p) = C1_col idxN := by
          have hBk : blockB0Kind p = Combinatorics.B0[p.1]'(by rw [B0_length_eq]; exact p.2) := by
            fin_cases p <;> rfl
          dsimp only [C1_col]
          rw [blockB0_tw_eq_namedObj D hCore T sigmaStar P t.1 p,
            collectionC1_eq_namedObj D hCore T sigmaStar P idxN, hNspec.1, hBk]
        rw [hEqN]
        by_cases hlt : idxN < pos_i
        · -- `idxN ∈ preIdx`, so `C1_col idxN ∈ PreSpan`, orthogonal to `triPre.obj₃ = L_{PreSpan}(Bi)`!
          have hIsSome : (C1ToN66 idxN).isSome = true := by
            rcases C1_partition_N66_extra.1 idxN with ⟨r, hr⟩ | ⟨tp, htp, _⟩
            · exact absurd hr (hNspec.2 r)
            · simp [htp]
          have hInPre : idxN ∈ preIdx := List.mem_filter.mpr
            ⟨List.mem_finRange idxN, by simp [hlt, hIsSome]⟩
          obtain ⟨a, ha, ha_eq⟩ := List.getElem_of_mem hInPre
          have hMemPre : PreSpan (C1_col idxN) := by
            rw [← ha_eq]; exact le_triangulatedSpan _ _ ⟨⟨a, ha⟩, rfl⟩
          intro n
          refine subsingleton_of_forall_eq 0 fun f => ?_
          let g : (C1_col idxN)⟦(-n)⟧ ⟶ triPre.obj₃ :=
            (shiftFunctor _ (-n)).map f ≫ (shiftFunctorCompIsoId _ n (-n) (by omega)).hom.app triPre.obj₃
          have hg : g = 0 := (leftMutationObj_mem_rightOrthogonal hPreAdm Bi g (PreSpan.le_shift (-n) _ hMemPre)).trans (zero_eq_zero_hom D)
          exact (shiftFunctor _ (-n)).map_injective (by
            simpa using (cancel_mono ((shiftFunctorCompIsoId _ n (-n) (by omega)).hom.app triPre.obj₃)).mp (by simpa [g] using hg))
        · -- `idxN > pos_i` (cannot equal `pos_i` since `idxN ≠ C1ExtraPos i`)!
          have hgt : pos_i < idxN := lt_of_le_of_ne (le_of_not_gt hlt) (hNspec.2 i).symm
          have hOrth1 : ExtVanish (C1_col idxN) triPre.obj₁ := by
            refine ((triangulatedSpan_le_iff (T := rightOrthAllShifts (C1_col idxN))).mpr ?_) triPre.obj₁ hPreObj1
            rintro _ ⟨a, rfl⟩
            have ha_lt : preIdx[a.1]'a.2 < pos_i := by
              have hMem := List.mem_filter.mp (List.getElem_mem a.2)
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hMem
              exact hMem.2.1
            exact hC1_full.1.2 _ _ (lt_trans ha_lt hgt)
          have hOrth2 : ExtVanish (C1_col idxN) Bi := hC1_full.1.2 pos_i idxN hgt
          exact extVanish_third_right_of_distTriangle hTriPre hOrth1 hOrth2
      intro Y f hY
      have hV : ExtVanish Y triPre.obj₃ :=
        ((triangulatedSpan_le_iff (T := leftOrthAllShifts triPre.obj₃)).mpr
          (by rintro _ ⟨t, p, rfl⟩; exact hGenN t p)) Y hY
      have hf0 : f ≫ (shiftFunctorZero _ ℤ).inv.app triPre.obj₃ = 0 ≫ (shiftFunctorZero _ ℤ).inv.app triPre.obj₃ :=
        (((extVanish_iff_forall_eq_zero.mp hV) 0 _).trans (zero_eq_zero_hom D)).trans zero_comp.symm
      exact ((cancel_mono ((shiftFunctorZero _ ℤ).inv.app triPre.obj₃)).mp hf0).trans (zero_eq_zero_hom D)
    -- Therefore `triPre.obj₃ ≅ leftMutationObj hN Bi ≅ (C6 i).obj`!
    rcases leftMutationObj_iso_of_distTriangle hN hTriPre rfl (hPre_le_N _ hPreObj1) hPre3_in_R with ⟨ePre⟩
    rcases hC6_iso_LM i with ⟨eCi⟩
    rcases hC6_iso_LM j with ⟨eCj⟩
    -- Now `Ext^•(C1_col pos_j, triPre.obj₃) = 0` since `pos_j > pos_i` and `pos_j > every preIdx`!
    have hBj_tri1 : ExtVanish (C1_col pos_j) triPre.obj₁ := by
      refine ((triangulatedSpan_le_iff (T := rightOrthAllShifts (C1_col pos_j))).mpr ?_) triPre.obj₁ hPreObj1
      rintro _ ⟨a, rfl⟩
      have ha_lt : preIdx[a.1]'a.2 < pos_i := by
        have hMem := List.mem_filter.mp (List.getElem_mem a.2)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hMem; exact hMem.2.1
      exact hC1_full.1.2 _ _ (lt_trans ha_lt hpos_lt)
    have hBj_Bi : ExtVanish (C1_col pos_j) Bi := hC1_full.1.2 pos_i pos_j hpos_lt
    have hBj_Ci : ExtVanish (C1_col pos_j) (C6 i).obj :=
      extVanish_of_iso_right (ePre ≪≫ eCi.symm) (extVanish_third_right_of_distTriangle hTriPre hBj_tri1 hBj_Bi)
    -- By adjunction `(5.1)`: `Ext^p(L_N(C1_col pos_j), (C6 i).obj) ≃ Ext^p(C1_col pos_j, (C6 i).obj) = 0`!
    intro n
    have hEq1 := extEquiv_of_fullyFaithful (k := k) R.ι (C6 j) (C6 i) n
    have hEq2 := extEquiv_of_isos (k := k) eCj (Iso.refl (C6 i).obj) n
    have hEq3 := leftMutationObj_homEquiv k hN (C1_col pos_j) (R.le_shift n _ (C6 i).property)
    exact ((hEq1.trans hEq2).trans hEq3).toEquiv.subsingleton_congr.mpr (hBj_Ci n)
  have hC6_exc : IsExceptionalCollection k C6 := ⟨hC6_exc_obj, hC6_semi⟩
  -- Step 4: Fullness of `C6` in `ℛ`!
  -- Show `𝒮_6 := triangulatedSpan (N ∨ range C6.obj) = ⊤` in `D^b(X)` (contains every generator of `C1_col`!),
  -- then use `hC6_adm : RightAdmissibleData C6_in_X` to prove `∀ Y : ℛ, Y ∈ C6_in_X`, hence `Y ∈ triangulatedSpan (range C6)`!
  let C6_X : Fin 6 → BoundedCoherentDerived D.X.X := fun i => (C6 i).obj
  have hC6_X_exc : IsExceptionalCollection k C6_X :=
    ⟨fun i => by
        have h := hC6_exc.1 i
        refine ⟨?_, fun n hn => (extEquiv_of_fullyFaithful (k := k) R.ι (C6 i) (C6 i) n).symm.toEquiv.subsingleton_congr.mpr (h.2 n hn)⟩
        let e0 : (C6_X i ⟶ C6_X i) ≃ₗ[k] (C6 i ⟶ C6 i) :=
          { toFun := R.ι.preimage, invFun := R.ι.map
            left_inv := fun f => R.ι.map_preimage f
            right_inv := fun g => R.ι.preimage_map g
            map_add' := fun f g => R.ι.map_injective (by
              rw [Functor.map_add, R.ι.map_preimage, R.ι.map_preimage, R.ι.map_preimage])
            map_smul' := fun r f => R.ι.map_injective (by
              dsimp only [RingHom.id_apply]
              rw [Functor.map_smul, R.ι.map_preimage, R.ι.map_preimage]) }
        exact ⟨e0.trans h.1.some⟩,
     fun i j hij n => (extEquiv_of_fullyFaithful (k := k) R.ι (C6 j) (C6 i) n).symm.toEquiv.subsingleton_congr.mpr (hC6_exc.2 i j hij n)⟩
  rcases P.bondal_rightAdmissible_of_exceptional C6_X hC6_X_exc with ⟨hC6X_adm⟩
  set C6X_span := triangulatedSpan (fun Y => ∃ i : Fin 6, Y = C6_X i)
  have hC6X_le_R : C6X_span ≤ R :=
    (triangulatedSpan_le_iff (T := R)).mpr (by rintro _ ⟨i, rfl⟩; exact (C6 i).property)
  set S6_all := triangulatedSpan (fun Y => N Y ∨ C6X_span Y)
  have hS6_full : ∀ Y : BoundedCoherentDerived D.X.X, S6_all Y := by
    have hC1_in_S6 : ∀ idx : Fin 72, S6_all (C1_col idx) := by
      intro idx
      rcases C1_partition_N66_extra.1 idx with ⟨i, rfl⟩ | ⟨tp, _, heq⟩
      · -- Extra bundle `C1_col (C1ExtraPos i)` sits in `N_i → B_i → L_N(B_i) ≅ C6_X i`!
        set tri := leftMutationTriangle hN (C1_col (C1ExtraPos i))
        have hTri := leftMutationTriangle_distinguished hN (C1_col (C1ExtraPos i))
        rcases hC6_iso_LM i with ⟨eCi⟩
        have h1 : S6_all tri.obj₁ := le_triangulatedSpan _ _ (Or.inl (hN.rightAdj.obj _).property)
        have h3 : S6_all tri.obj₃ :=
          S6_all.prop_of_iso eCi (le_triangulatedSpan _ _ (Or.inr (le_triangulatedSpan _ _ ⟨i, rfl⟩)))
        exact prop_of_distTriang tri hTri h1 h3
      · -- Non-extra bundle lies in `N ≤ S6_all`!
        have hC1_eq := collectionC1_eq_namedObj D hCore T sigmaStar P idx
        have hB0_eq := blockB0_tw_eq_namedObj D hCore T sigmaStar P tp.1.1 tp.2
        have hInN : N (C1_col idx) := by
          have hBk : blockB0Kind tp.2 = Combinatorics.B0[tp.2.1]'(by rw [B0_length_eq]; exact tp.2.2) := by
            rcases tp with ⟨_, p⟩; fin_cases p <;> rfl
          dsimp only [C1_col]; rw [hC1_eq, heq, hBk, ← hB0_eq]; exact le_triangulatedSpan _ _ ⟨tp.1, tp.2, rfl⟩
        exact le_triangulatedSpan _ _ (Or.inl hInN)
    intro Y
    exact ((triangulatedSpan_le_iff (T := S6_all)).mpr (by rintro _ ⟨idx, rfl⟩; exact hC1_in_S6 idx)) Y (hC1_full.2 Y)
  -- For any `A : R.FullSubcategory`, `L_{C6X_span}(A.obj) ∈ R ∩ C6X_span^⊥ = S6_all^⊥ = 0`, so `A.obj ∈ C6X_span`!
  have hR_le_C6X : ∀ A : R.FullSubcategory, C6X_span A.obj := by
    intro A
    set TL := leftMutationTriangle hC6X_adm A.obj
    have hTL := leftMutationTriangle_distinguished hC6X_adm A.obj
    have h1 : C6X_span TL.obj₁ := (hC6X_adm.rightAdj.obj A.obj).property
    have h3_R : R TL.obj₃ :=
      prop_of_distTriang TL.rotate (rot_of_distTriang TL hTL) A.property (R.le_shift 1 _ (hC6X_le_R _ h1))
    have h3_C6 := leftMutationObj_mem_rightOrthogonal hC6X_adm A.obj
    have h3_orth : ExtVanish TL.obj₃ TL.obj₃ := by
      have hSub : (fun Y => N Y ∨ C6X_span Y) ≤ leftOrthAllShifts TL.obj₃ := by
        rintro Y (hYN | hYC) n
        · refine subsingleton_of_forall_eq 0 fun f => ?_
          let g : Y⟦(-n)⟧ ⟶ TL.obj₃ :=
            (shiftFunctor _ (-n)).map f ≫ (shiftFunctorCompIsoId _ n (-n) (by omega)).hom.app TL.obj₃
          have hg : g = 0 := (h3_R g (N.le_shift (-n) Y hYN)).trans (zero_eq_zero_hom D)
          exact (shiftFunctor _ (-n)).map_injective (by
            simpa using (cancel_mono ((shiftFunctorCompIsoId _ n (-n) (by omega)).hom.app TL.obj₃)).mp (by simpa [g] using hg))
        · refine subsingleton_of_forall_eq 0 fun f => ?_
          let g : Y⟦(-n)⟧ ⟶ TL.obj₃ :=
            (shiftFunctor _ (-n)).map f ≫ (shiftFunctorCompIsoId _ n (-n) (by omega)).hom.app TL.obj₃
          have hg : g = 0 := (h3_C6 g (C6X_span.le_shift (-n) Y hYC)).trans (zero_eq_zero_hom D)
          exact (shiftFunctor _ (-n)).map_injective (by
            simpa using (cancel_mono ((shiftFunctorCompIsoId _ n (-n) (by omega)).hom.app TL.obj₃)).mp (by simpa [g] using hg))
      exact ((triangulatedSpan_le_iff (T := leftOrthAllShifts TL.obj₃)).mpr hSub) TL.obj₃ (hS6_full TL.obj₃)
    have hz3 : IsZero TL.obj₃ := by
      rw [IsZero.iff_id_eq_zero]
      have h0 : 𝟙 TL.obj₃ ≫ (shiftFunctorZero _ ℤ).inv.app TL.obj₃ = 0 :=
        ((extVanish_iff_forall_eq_zero.mp h3_orth) 0 _).trans (zero_eq_zero_hom D)
      exact (cancel_mono ((shiftFunctorZero _ ℤ).inv.app TL.obj₃)).mp (by simpa using h0)
    have hIso1 : IsIso TL.mor₁ := (TL.isZero₃_iff_isIso₁ hTL).mp hz3
    exact C6X_span.prop_of_iso (@asIso _ _ _ _ TL.mor₁ hIso1) h1
  -- Lift `C6X_span A.obj` to `triangulatedSpan (range C6) A` in `R.FullSubcategory`!
  refine ⟨hC6_exc, fun A => ?_⟩
  let Q : ObjectProperty (BoundedCoherentDerived D.X.X) :=
    fun Y => ∃ hY : R Y, triangulatedSpan (fun Z : R.FullSubcategory => ∃ i : Fin 6, Z = C6 i) ⟨Y, hY⟩
  have hQ_iso : Q.IsClosedUnderIsomorphisms :=
    { of_iso := fun {X Y} e ⟨hX, hSpan⟩ =>
        ⟨R.prop_of_iso e hX,
          (triangulatedSpan _).prop_of_iso (R.ι.preimageIso (X := ⟨X, hX⟩) (Y := ⟨Y, R.prop_of_iso e hX⟩) e) hSpan⟩ }
  have hQ_zero : Q.ContainsZero :=
    { exists_zero := ⟨(0 : R.FullSubcategory).obj, R.ι.map_isZero (isZero_zero _),
        Exists.intro (0 : R.FullSubcategory).property ((triangulatedSpan _).prop_of_isZero (isZero_zero _))⟩ }
  have hQ_shift : Q.IsStableUnderShift ℤ :=
    { isStableUnderShiftBy := fun n =>
        { le_shift := fun X hQX => by
            rcases hQX with ⟨hX, hSpan⟩
            let XR : R.FullSubcategory := ⟨X, hX⟩
            have eSh : (XR⟦n⟧).obj ≅ X⟦n⟧ := (R.ι.commShiftIso n).app XR
            have hSn := (triangulatedSpan _).le_shift n XR hSpan
            exact hQ_iso.of_iso eSh (Exists.intro (XR⟦n⟧).property hSn) } }
  have hQ_tri2 : Q.IsTriangulatedClosed₂ :=
    ObjectProperty.IsTriangulatedClosed₂.mk' fun tri hTri hQ1 hQ3 => by
      rcases hQ1 with ⟨h1, hS1⟩
      rcases hQ3 with ⟨h3, hS3⟩
      have h2R : R tri.obj₂ := prop_of_distTriang tri hTri h1 h3
      let f3 : (⟨tri.obj₃, h3⟩ : R.FullSubcategory) ⟶ (⟨tri.obj₁, h1⟩ : R.FullSubcategory)⟦(1 : ℤ)⟧ :=
        R.ι.preimage (tri.mor₃ ≫ ((R.ι.commShiftIso 1).app ⟨tri.obj₁, h1⟩).inv)
      have hRot2 : tri.rotate.rotate ∈ distTriang (BoundedCoherentDerived D.X.X) :=
        rot_of_distTriang _ (rot_of_distTriang tri hTri)
      have hDm := distinguished_cocone_triangle f3
      let T_Dm : Triangle R.FullSubcategory :=
        Triangle.mk f3 hDm.choose_spec.choose hDm.choose_spec.choose_spec.choose
      have hT_Dm : T_Dm ∈ distTriang R.FullSubcategory := hDm.choose_spec.choose_spec.choose_spec
      have hMapDm := R.ι.map_distinguished T_Dm hT_Dm
      have hComm : (R.ι.mapTriangle.obj T_Dm).mor₁ ≫ ((R.ι.commShiftIso 1).app ⟨tri.obj₁, h1⟩).hom =
          𝟙 tri.obj₃ ≫ tri.rotate.rotate.mor₁ := by
        dsimp only [Functor.mapTriangle_obj, Triangle.rotate, Triangle.mk, T_Dm, f3]
        rw [R.ι.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
      obtain ⟨u, hu₁, hu₂⟩ := complete_distinguished_triangle_morphism _ _ hMapDm hRot2
        (𝟙 tri.obj₃) (((R.ι.commShiftIso 1).app ⟨tri.obj₁, h1⟩).hom) hComm
      let φ : R.ι.mapTriangle.obj T_Dm ⟶ tri.rotate.rotate := ⟨𝟙 _, _, u, hComm, hu₁, hu₂⟩
      have hIsoU : IsIso φ.hom₃ := isIso₃_of_isIso₁₂ φ hMapDm hRot2 (by change IsIso (𝟙 _); infer_instance)
        (by change IsIso (((R.ι.commShiftIso 1).app ⟨tri.obj₁, h1⟩).hom); infer_instance)
      have eShift : T_Dm.obj₃.obj ≅ tri.obj₂⟦(1 : ℤ)⟧ := @asIso _ _ _ _ u hIsoU
      have hTDm3_span : triangulatedSpan (fun Z : R.FullSubcategory => ∃ i : Fin 6, Z = C6 i) T_Dm.obj₃ :=
        prop_of_distTriang (P := triangulatedSpan (fun Z : R.FullSubcategory => ∃ i : Fin 6, Z = C6 i))
          T_Dm.rotate (rot_of_distTriang T_Dm hT_Dm)
          ((triangulatedSpan _).le_shift 1 _ hS1) ((triangulatedSpan _).le_shift 1 _ hS3)
      have hUnsh : triangulatedSpan (fun Z : R.FullSubcategory => ∃ i : Fin 6, Z = C6 i) (T_Dm.obj₃⟦(-1 : ℤ)⟧) :=
        (triangulatedSpan _).le_shift (-1) _ hTDm3_span
      have eFinal : (T_Dm.obj₃⟦(-1 : ℤ)⟧).obj ≅ tri.obj₂ :=
        (R.ι.commShiftIso (-1 : ℤ)).app T_Dm.obj₃ ≪≫
          (shiftFunctor _ (-1 : ℤ)).mapIso eShift ≪≫
          (shiftFunctorCompIsoId _ 1 (-1) (by omega)).app tri.obj₂
      exact ⟨h2R, (triangulatedSpan _).prop_of_iso
        (R.ι.preimageIso (X := T_Dm.obj₃⟦(-1 : ℤ)⟧) (Y := ⟨tri.obj₂, h2R⟩) eFinal) hUnsh⟩
  have hQ_tri : Q.IsTriangulated := {}
  have hC6_le_Q : C6X_span ≤ Q :=
    (triangulatedSpan_le_iff (T := Q)).mpr (by
      rintro _ ⟨i, rfl⟩
      exact ⟨(C6 i).property, le_triangulatedSpan _ _ ⟨i, rfl⟩⟩)
  obtain ⟨_, hSpanA⟩ := hC6_le_Q A.obj (hR_le_C6X A)
  exact hSpanA

/-! ### 4. Proposition 5.3: Complete 12-Column Adjunction Table in `ℛ` -/

/-- Exact `k`-linear `Ext` transfer from `τ_ℛ^m(E/F)` to `𝒮^{3ωᵢ}(m) → 𝒮^{3ωⱼ}(0)` for `0 ≤ m ≤ 11`. -/
lemma prop_5_3_hom_equiv
    (hN : RightAdmissibleData (N_def D hCore T))
    (hB0 : RightAdmissibleData (triangulatedSpan (fun Y => ∃ i : Fin 6, Y = B0_def D hCore i)))
    [HasZeroObject (R_def D hCore T).FullSubcategory]
    [HasShift (R_def D hCore T).FullSubcategory ℤ]
    [Preadditive (R_def D hCore T).FullSubcategory]
    [∀ n : ℤ, (shiftFunctor (R_def D hCore T).FullSubcategory n).Additive]
    [Pretriangulated (R_def D hCore T).FullSubcategory]
    [Linear k (R_def D hCore T).FullSubcategory]
    [(R_def D hCore T).ι.Additive] [(R_def D hCore T).ι.CommShift ℤ]
    [(R_def D hCore T).ι.IsTriangulated] [(R_def D hCore T).ι.Linear k]
    (tauR : (R_def D hCore T).FullSubcategory ≌ (R_def D hCore T).FullSubcategory)
    (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hOct : IsTriangulated (BoundedCoherentDerived D.X.X))
    (hTauR : ∀ A : (R_def D hCore T).FullSubcategory,
      Nonempty ((tauR.functor.obj A).obj ≅ inducedPolarizationObj T hB0 A.obj))
    (A B : (R_def D hCore T).FullSubcategory)
    (kA kB : Kind)
    (hA : A.obj = namedObj D hCore P.cohAll T (kA, -1))
    (hB : B.obj = namedObj D hCore P.cohAll T (kB, -1))
    (m : ℕ) (hm : m ≤ 11) (p : ℤ) :
    Nonempty (((functorPow tauR.functor m).obj A ⟶ B⟦p⟧) ≃ₗ[k]
      (namedObj D hCore P.cohAll T (kA, (m : ℤ)) ⟶ (namedObj D hCore P.cohAll T (kB, 0))⟦p⟧)) := by
  let R := R_def D hCore T
  rcases lemma_5_2_tauR_powers D hCore T hN hB0 tauR hOct hTauR A m hm with ⟨eLM⟩
  have e1 := extEquiv_of_fullyFaithful (k := k) R.ι ((functorPow tauR.functor m).obj A) B p
  have e2 := extEquiv_of_isos (k := k) eLM (Iso.refl B.obj) p
  have e3 := leftMutationObj_homEquiv k hN (Nat.iterate T.functor.obj m A.obj) (R.le_shift p _ B.property)
  have e4 := extEquiv_of_equiv (k := k) T (Nat.iterate T.functor.obj m A.obj) B.obj p
  have eL : T.functor.obj (Nat.iterate T.functor.obj m A.obj) ≅ namedObj D hCore P.cohAll T (kA, (m : ℤ)) := by
    rw [hA, ← Function.iterate_succ_apply' T.functor.obj m]
    have h := namedObj_twist_iso D hCore T sigmaStar P kA ((m + 1 : ℕ) : ℤ) (-1)
    have hadd : ((m + 1 : ℕ) : ℤ) + -1 = (m : ℤ) := by omega
    rw [hadd] at h
    simpa only [twistByInt_ofNat] using h
  have eR : T.functor.obj B.obj ≅ namedObj D hCore P.cohAll T (kB, 0) := by
    rw [hB]
    have h := namedObj_twist_iso D hCore T sigmaStar P kB ((1 : ℕ) : ℤ) (-1)
    have hadd : ((1 : ℕ) : ℤ) + (-1) = 0 := by omega
    rw [hadd] at h
    simpa only [twistByInt_ofNat, Function.iterate_one] using h
  have e5 := extEquiv_of_isos (k := k) eL eR p
  exact ⟨(((e1.trans e2).trans e3).trans e4).trans e5⟩

/-- **Proposition 5.3 (Complete 12-Column Adjunction Table in `ℛ`):**
For every `m : Fin 12`, yields exact vanishing / 1-dimensional `Ext^d ≃ₗ[k] k` for
`(τ_ℛ^m E, E)`, `(τ_ℛ^m F, E)`, `(τ_ℛ^m F, F)`, and `(τ_ℛ^m E, F)`! -/
theorem prop_5_3_ext_table
    (hN : RightAdmissibleData (N_def D hCore T))
    (hB0 : RightAdmissibleData (triangulatedSpan (fun Y => ∃ i : Fin 6, Y = B0_def D hCore i)))
    [HasZeroObject (R_def D hCore T).FullSubcategory]
    [HasShift (R_def D hCore T).FullSubcategory ℤ]
    [Preadditive (R_def D hCore T).FullSubcategory]
    [∀ n : ℤ, (shiftFunctor (R_def D hCore T).FullSubcategory n).Additive]
    [Pretriangulated (R_def D hCore T).FullSubcategory]
    [Linear k (R_def D hCore T).FullSubcategory]
    [(R_def D hCore T).ι.Additive] [(R_def D hCore T).ι.CommShift ℤ]
    [(R_def D hCore T).ι.IsTriangulated] [(R_def D hCore T).ι.Linear k]
    (tauR : (R_def D hCore T).FullSubcategory ≌ (R_def D hCore T).FullSubcategory)
    (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hOct : IsTriangulated (BoundedCoherentDerived D.X.X))
    (hTauR : ∀ A : (R_def D hCore T).FullSubcategory,
      Nonempty ((tauR.functor.obj A).obj ≅ inducedPolarizationObj T hB0 A.obj))
    (hE : R_def D hCore T (T.inverse.obj (pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1)))
    (hF : R_def D hCore T (T.inverse.obj (pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6)))
    (m : Fin 12) :
    let ER : (R_def D hCore T).FullSubcategory := ⟨T.inverse.obj (pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1), hE⟩
    let FR : (R_def D hCore T).FullSubcategory := ⟨T.inverse.obj (pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6), hF⟩
    -- (1) `(τ_ℛ^m E, E)` and `(τ_ℛ^m F, F)`
    ((match (prop_5_3_expected m.1).1 with
      | some [] => ExtVanish ((functorPow tauR.functor m.1).obj ER) ER ∧ ExtVanish ((functorPow tauR.functor m.1).obj FR) FR
      | some [(d, _)] =>
          (Nonempty (((functorPow tauR.functor m.1).obj ER ⟶ ER⟦(d : ℤ)⟧) ≃ₗ[k] k) ∧
           ∀ p : ℤ, p ≠ d → Subsingleton ((functorPow tauR.functor m.1).obj ER ⟶ ER⟦p⟧)) ∧
          (Nonempty (((functorPow tauR.functor m.1).obj FR ⟶ FR⟦(d : ℤ)⟧) ≃ₗ[k] k) ∧
           ∀ p : ℤ, p ≠ d → Subsingleton ((functorPow tauR.functor m.1).obj FR ⟶ FR⟦p⟧))
      | _ => True) ∧
    -- (2) `(τ_ℛ^m F, E)` and `(τ_ℛ^m E, F)`
     (match (prop_5_3_expected m.1).2 with
      | some [] => ExtVanish ((functorPow tauR.functor m.1).obj FR) ER ∧ ExtVanish ((functorPow tauR.functor m.1).obj ER) FR
      | some [(d, _)] =>
          (Nonempty (((functorPow tauR.functor m.1).obj FR ⟶ ER⟦(d : ℤ)⟧) ≃ₗ[k] k) ∧
           ∀ p : ℤ, p ≠ d → Subsingleton ((functorPow tauR.functor m.1).obj FR ⟶ ER⟦p⟧)) ∧
          (Nonempty (((functorPow tauR.functor m.1).obj ER ⟶ FR⟦(d : ℤ)⟧) ≃ₗ[k] k) ∧
           ∀ p : ℤ, p ≠ d → Subsingleton ((functorPow tauR.functor m.1).obj ER ⟶ FR⟦p⟧))
      | _ => True)) := by
  intro ER FR
  have hE_eq : ER.obj = namedObj D hCore P.cohAll T (.S1 3, -1) := by
    simp [ER, namedObj, irredObj, twistByInt_neg_one]
  have hF_eq : FR.obj = namedObj D hCore P.cohAll T (.S6 3, -1) := by
    simp [FR, namedObj, irredObj, twistByInt_neg_one]
  have hTab := prop_5_3_table_proof m
  have hEquivEE := prop_5_3_hom_equiv D hCore T sigmaStar hN hB0 tauR P hOct hTauR ER ER (.S1 3) (.S1 3) hE_eq hE_eq m.1 (by omega)
  have hEquivFF := prop_5_3_hom_equiv D hCore T sigmaStar hN hB0 tauR P hOct hTauR FR FR (.S6 3) (.S6 3) hF_eq hF_eq m.1 (by omega)
  have hEquivFE := prop_5_3_hom_equiv D hCore T sigmaStar hN hB0 tauR P hOct hTauR FR ER (.S6 3) (.S1 3) hF_eq hE_eq m.1 (by omega)
  have hEquivEF := prop_5_3_hom_equiv D hCore T sigmaStar hN hB0 tauR P hOct hTauR ER FR (.S1 3) (.S6 3) hE_eq hF_eq m.1 (by omega)
  have hSig0 : sigma (0 : Wt) = Combinatorics.mk 0 0 0 0 0 0 := by decide
  have h0eq : (0 : Wt) = Combinatorics.mk 0 0 0 0 0 0 := by decide
  constructor
  · fin_cases m <;> simp only [prop_5_3_expected] at hTab ⊢
    -- m = 0, 3, 8, 11 have single trivial `(d, 0)`, others have `[]`!
    all_goals
      try exact ⟨fun p => (hEquivEE p).some.toEquiv.subsingleton_congr.mpr (P.bbw_irr_ext_vanish _ _ hTab.1 p),
                 fun p => (hEquivFF p).some.toEquiv.subsingleton_congr.mpr (P.bbw_irr_ext_vanish _ _ (by simpa using hTab.2.2.1) p)⟩
    all_goals
      have h1 := P.bbw_irr_single_trivial_ext _ _ _ (by simpa [h0eq] using hTab.1)
      have h2 := P.bbw_irr_single_trivial_ext _ _ _ (by simpa [hSig0] using hTab.2.2.1)
      exact ⟨⟨⟨(hEquivEE _).some.trans h1.1.some⟩, fun p hp => (hEquivEE p).some.toEquiv.subsingleton_congr.mpr (h1.2 p hp)⟩,
             ⟨⟨(hEquivFF _).some.trans h2.1.some⟩, fun p hp => (hEquivFF p).some.toEquiv.subsingleton_congr.mpr (h2.2 p hp)⟩⟩
  · fin_cases m <;> simp only [prop_5_3_expected] at hTab ⊢
    all_goals
      try exact ⟨fun p => (hEquivFE p).some.toEquiv.subsingleton_congr.mpr (P.bbw_irr_ext_vanish _ _ hTab.2.1 p),
                 fun p => (hEquivEF p).some.toEquiv.subsingleton_congr.mpr (P.bbw_irr_ext_vanish _ _ hTab.2.2.2 p)⟩
    all_goals
      have h1 := P.bbw_irr_single_trivial_ext _ _ _ (by simpa [h0eq] using hTab.2.1)
      have h2 := P.bbw_irr_single_trivial_ext _ _ _ (by simpa [h0eq] using hTab.2.2.2)
      exact ⟨⟨⟨(hEquivFE _).some.trans h1.1.some⟩, fun p hp => (hEquivFE p).some.toEquiv.subsingleton_congr.mpr (h1.2 p hp)⟩,
             ⟨⟨(hEquivEF _).some.trans h2.1.some⟩, fun p hp => (hEquivEF p).some.toEquiv.subsingleton_congr.mpr (h2.2 p hp)⟩⟩

/-! ### 5. Proposition 5.4: Adjacent `τ_ℛ`-Ext (`Ext^•_ℛ(E, τ_ℛ E) = k[+1]`) via Euler Operator & Rank-Nullity -/

/-- **Proposition 5.4 (Section 5 of the paper.2):**
`Ext^{-1}_ℛ(E, τ_ℛ E) ≃ₗ[k] k` and `Ext^p_ℛ(E, τ_ℛ E) = 0` for all `p ≠ -1`!
The evaluation triangle and surjectivity are derived from BBW and the base-point data.
The long exact sequence and rank-nullity give the remaining one-dimensional group. -/
theorem prop_5_4_adjacent_ext
    (hN : RightAdmissibleData (N_def D hCore T))
    (hB0 : RightAdmissibleData (triangulatedSpan (fun Y => ∃ i : Fin 6, Y = B0_def D hCore i)))
    [HasZeroObject (R_def D hCore T).FullSubcategory]
    [HasShift (R_def D hCore T).FullSubcategory ℤ]
    [Preadditive (R_def D hCore T).FullSubcategory]
    [∀ n : ℤ, (shiftFunctor (R_def D hCore T).FullSubcategory n).Additive]
    [Pretriangulated (R_def D hCore T).FullSubcategory]
    [Linear k (R_def D hCore T).FullSubcategory]
    [(R_def D hCore T).ι.Additive] [(R_def D hCore T).ι.CommShift ℤ]
    [(R_def D hCore T).ι.IsTriangulated] [(R_def D hCore T).ι.Linear k]
    [HasFiniteBiproducts (R_def D hCore T).FullSubcategory]
    (tauR sigmaR : (R_def D hCore T).FullSubcategory ≌ (R_def D hCore T).FullSubcategory)
    (serreR : SerreFunctorData k (R_def D hCore T).FullSubcategory)
    (P12 : PrintedInputsThm12 D hCore T sigmaStar (tauR := tauR) (sigmaR := sigmaR) (serreR := serreR))
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    (hTauR : ∀ A : (R_def D hCore T).FullSubcategory,
      Nonempty ((tauR.functor.obj A).obj ≅ inducedPolarizationObj T hB0 A.obj))
    (hE : R_def D hCore T (T.inverse.obj (pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1))) :
    let ER : (R_def D hCore T).FullSubcategory :=
      ⟨T.inverse.obj (pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1), hE⟩
    Nonempty ((ER ⟶ (tauR.functor.obj ER)⟦(-1 : ℤ)⟧) ≃ₗ[k] k) ∧
    ∀ p : ℤ, p ≠ -1 → Subsingleton (ER ⟶ (tauR.functor.obj ER)⟦p⟧) := by
  intro ER
  let P := P12.P11
  let R := R_def D hCore T
  let S3w1 := pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1
  let S2w1 := pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1
  let E := T.inverse.obj S3w1
  have hE_eq : E = namedObj D hCore P.cohAll T (.S1 3, -1) := by
    simp [E, S3w1, namedObj, irredObj, twistByInt_neg_one]
  -- BBW on the three original pairs. The two dimensions 27 come from
  -- the fundamental weights, before forming any evaluation triangle.
  have hA_eq : S2w1 = namedObj D hCore P.cohAll T (.S1 2, 0) := by
    simp [S2w1, namedObj, irredObj, twistByInt_zero]
  have hB_eq : S3w1 = namedObj D hCore P.cohAll T (.S1 3, 0) := by
    simp [S3w1, namedObj, irredObj, twistByInt_zero]
  have hA : IsExceptional k S2w1 := by
    rw [hA_eq]
    exact P.bbw_irr_exceptional _ (Or.inr ⟨2, by decide, by decide, Or.inl rfl⟩)
  obtain ⟨_, hEA, _, hAB, hEB, hProd, hLarge, hSmall⟩ := prop_5_4_bbw_proof
  have d6 : dimE6 (Combinatorics.mk 0 0 0 0 0 1) = 27 :=
    prop_3_4_gram_proof.2.2.2.2.2.2
  have d1 : dimE6 (Combinatorics.mk 1 0 0 0 0 0) = 27 := by
    rw [d6, hLarge, hSmall] at hProd
    linarith
  have bbEA := P12.bbw_degree_zero (.S1 3, -1) (.S1 2, 0)
    [Combinatorics.mk 0 0 0 0 0 1] hEA
  have bbAB := P12.bbw_degree_zero (.S1 2, 0) (.S1 3, 0)
    [Combinatorics.mk 1 0 0 0 0 0] hAB
  have bbEB := P12.bbw_degree_zero (.S1 3, -1) (.S1 3, 0)
    [Combinatorics.mk 1 0 0 0 0 1, Combinatorics.mk 0 1 0 0 0 0] hEB
  dsimp only [List.map, List.sum_cons, List.sum_nil, add_zero] at bbEA bbAB bbEB
  rw [← hE_eq, ← hA_eq, d6] at bbEA
  rw [← hA_eq, ← hB_eq, d1] at bbAB
  rw [← hE_eq, ← hB_eq] at bbEB
  have dEA : Module.finrank k (E ⟶ S2w1) = 27 := by exact_mod_cast bbEA.2.1
  have dAB : Module.finrank k (S2w1 ⟶ S3w1) = 27 := by exact_mod_cast bbAB.2.1
  obtain ⟨s⟩ := P12.section_at_point
  -- Construct the evaluation triangle and use the cubic fiber calculation.
  obtain ⟨W, K1, triK, hK1, hK2, hK3, hTriK, hW_in_S2w1, hS2w1_orth_K1,
    hEW_hi, hES3_hi, hFinW, hFinS3, hDimW, hDimS3, hSurj⟩ :=
    E6Adjoint.Derived.EulerFiber.evaluation_and_composition E S2w1 S3w1 s hA
      bbAB.1 bbEA.1 dAB dEA bbAB.2.2 bbEA.2.2 bbEB.2.2
  haveI := hFinW
  haveI := hFinS3
  -- Step 2: Prove `Ext^p(E, K1) = k` for `p = -1` and `0` for `p ≠ -1` by LES + rank-nullity!
  let μ : (E ⟶ W) →ₗ[k] (E ⟶ S3w1) :=
    { toFun := fun f => f ≫ (eqToHom hK1.symm ≫ triK.mor₁ ≫ eqToHom hK2)
      map_add' := fun f g => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun r f => Linear.smul_comp _ _ _ r f _ }
  have hμ_surj : Function.Surjective μ := hSurj
  have hKerDim : Module.finrank k (LinearMap.ker μ) = 1 := by
    have hRN := LinearMap.finrank_range_add_finrank_ker μ
    rw [LinearMap.range_eq_top.mpr hμ_surj, finrank_top, hDimW, hDimS3] at hRN
    omega
  have hKerEquiv : Nonempty (LinearMap.ker μ ≃ₗ[k] k) := by
    have hb := Module.finBasisOfFinrankEq k (LinearMap.ker μ) hKerDim
    exact ⟨hb.equivFun.trans (LinearEquiv.funUnique (Fin 1) k k)⟩
  -- Connecting isomorphism `(E ⟶ K1⟦-1⟧) ≃ₗ[k] LinearMap.ker μ` via `triK.invRotate`!
  -- `triK.invRotate : triK.obj₃⟦-1⟧ ⟶ triK.obj₁ (= W) ⟶[triK.mor₁] triK.obj₂ (= S3w1) ⟶ triK.obj₃`!
  have hK1_m1 : Nonempty ((E ⟶ K1⟦(-1 : ℤ)⟧) ≃ₗ[k] k) := by
    have hTriInv := inv_rot_of_distTriang triK hTriK
    let toKer : (E ⟶ K1⟦(-1 : ℤ)⟧) →ₗ[k] LinearMap.ker μ :=
      { toFun := fun f =>
          ⟨f ≫ (shiftFunctor _ (-1 : ℤ)).map (eqToHom hK3.symm) ≫ triK.invRotate.mor₁ ≫ eqToHom hK1, by
            rw [LinearMap.mem_ker]
            dsimp only [μ, LinearMap.coe_mk, AddHom.coe_mk]
            have hZero12 := comp_distTriang_mor_zero₁₂ _ hTriInv
            have hAll : (f ≫ (shiftFunctor _ (-1 : ℤ)).map (eqToHom hK3.symm) ≫
                triK.invRotate.mor₁ ≫ eqToHom hK1) ≫ (eqToHom hK1.symm ≫ triK.mor₁ ≫ eqToHom hK2) =
                @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ Preadditive.preadditiveHasZeroMorphisms _ _)) := by
              simp only [Category.assoc]
              rw [← Category.assoc (eqToHom hK1) (eqToHom hK1.symm), eqToHom_trans, eqToHom_refl, Category.id_comp]
              have hKill : triK.invRotate.mor₁ ≫ triK.mor₁ =
                  @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ Preadditive.preadditiveHasZeroMorphisms _ _)) := hZero12
              rw [← Category.assoc triK.invRotate.mor₁ triK.mor₁ (eqToHom hK2), hKill]
              exact ((congrArg (fun φ => f ≫ (shiftFunctor _ (-1 : ℤ)).map (eqToHom hK3.symm) ≫ φ ≫ eqToHom hK2) (zero_eq_zero_hom D)).trans
                (by rw [zero_comp, comp_zero, comp_zero])).trans (zero_eq_zero_hom D)
            exact hAll⟩
        map_add' := fun f g => Subtype.ext (Preadditive.add_comp _ _ _ f g _)
        map_smul' := fun r f => Subtype.ext (Linear.smul_comp _ _ _ r f _) }
    have hBij : Function.Bijective toKer := by
      constructor
      · intro f g hfg
        apply sub_eq_zero.mp
        have hdiff : ((f - g) ≫ (shiftFunctor _ (-1 : ℤ)).map (eqToHom hK3.symm)) ≫
            triK.invRotate.mor₁ ≫ eqToHom hK1 = 0 := by
          have h0 : (toKer (f - g) : E ⟶ W) =
              @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ Preadditive.preadditiveHasZeroMorphisms _ _)) := by
            have := congrArg Subtype.val (by rw [map_sub, hfg, sub_self] : toKer (f - g) = 0)
            simpa only [ZeroMemClass.coe_zero] using this
          simpa only [toKer, LinearMap.coe_mk, AddHom.coe_mk, Category.assoc] using h0.trans (zero_eq_zero_hom D)
        have h1 : ((f - g) ≫ (shiftFunctor _ (-1 : ℤ)).map (eqToHom hK3.symm)) ≫ triK.invRotate.mor₁ = 0 :=
          (cancel_mono (eqToHom hK1)).mp (by simpa [Category.assoc] using hdiff)
        have hTriInv2 := inv_rot_of_distTriang _ hTriInv
        obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ hTriInv2 _ (h1.trans (zero_eq_zero_hom D))
        have hu0 : u = 0 := by
          have hSub : Subsingleton (E ⟶ triK.obj₂⟦(-1 : ℤ)⟧) := by rw [hK2]; exact hES3_hi (-1) (by omega)
          exact @Subsingleton.elim _ hSub u 0
        have hfg0 : (f - g) ≫ (shiftFunctor _ (-1 : ℤ)).map (eqToHom hK3.symm) = 0 := by
          rw [hu, hu0]
          exact ((congrArg (fun φ => φ ≫ _) (zero_eq_zero_hom D)).trans zero_comp).trans (zero_eq_zero_hom D)
        have hzc : (0 : E ⟶ K1⟦(-1 : ℤ)⟧) ≫ (shiftFunctor _ (-1 : ℤ)).map (eqToHom hK3.symm) = 0 := Limits.zero_comp
        exact ((cancel_mono ((shiftFunctor _ (-1 : ℤ)).map (eqToHom hK3.symm))).mp (hfg0.trans hzc.symm)).trans
          (zero_eq_zero_hom D (z2 := Preadditive.preadditiveHasZeroMorphisms))
      · rintro ⟨w, hw⟩
        rw [LinearMap.mem_ker] at hw
        change w ≫ (eqToHom hK1.symm ≫ triK.mor₁ ≫ eqToHom hK2) =
          @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ Preadditive.preadditiveHasZeroMorphisms _ _)) at hw
        have hw2 : (w ≫ eqToHom hK1.symm) ≫ triK.invRotate.mor₂ =
            @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ Preadditive.preadditiveHasZeroMorphisms _ _)) := by
          have hw0 : ((w ≫ eqToHom hK1.symm) ≫ triK.invRotate.mor₂) ≫ eqToHom hK2 = 0 := by
            have h0 : w ≫ eqToHom hK1.symm ≫ triK.mor₁ ≫ eqToHom hK2 = 0 := hw.trans (zero_eq_zero_hom D)
            simpa [Triangle.invRotate, Category.assoc] using h0
          have hzc : (0 : E ⟶ triK.obj₂) ≫ eqToHom hK2 = 0 := Limits.zero_comp
          exact ((cancel_mono (eqToHom hK2)).mp (hw0.trans hzc.symm)).trans (zero_eq_zero_hom D)
        obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ hTriInv (w ≫ eqToHom hK1.symm) hw2
        refine ⟨u ≫ (shiftFunctor _ (-1 : ℤ)).map (eqToHom hK3), Subtype.ext ?_⟩
        dsimp only [toKer, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Category.assoc]
        rw [← Category.assoc ((shiftFunctor _ (-1 : ℤ)).map (eqToHom hK3)) ((shiftFunctor _ (-1 : ℤ)).map (eqToHom hK3.symm)),
          ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
          (shiftFunctor _ (-1 : ℤ)).map_id, Category.id_comp, ← Category.assoc u triK.invRotate.mor₁, ← hu,
          Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    exact ⟨(LinearEquiv.ofBijective toKer hBij).trans hKerEquiv.some⟩
  have hK1_other : ∀ p : ℤ, p ≠ -1 → Subsingleton (E ⟶ K1⟦p⟧) := by
    intro p hp
    by_cases hp0 : p = 0
    · subst hp0
      -- `p = 0`: apply `triK` directly (NO `shiftFunctorZero` sign chasing!)
      refine subsingleton_of_forall_eq 0 fun f => ?_
      let f0 : E ⟶ triK.obj₃ := f ≫ (shiftFunctorZero _ ℤ).hom.app K1 ≫ eqToHom hK3.symm
      have hf03 : f0 ≫ triK.mor₃ = 0 := by
        have hSub : Subsingleton (E ⟶ W⟦(1 : ℤ)⟧) := hEW_hi 1 (by omega)
        have h0 : (f0 ≫ triK.mor₃) ≫ (shiftFunctor _ (1 : ℤ)).map (eqToHom hK1) = 0 :=
          @Subsingleton.elim _ hSub _ 0
        exact (cancel_mono ((shiftFunctor _ (1 : ℤ)).map (eqToHom hK1))).mp (by simpa [Category.assoc] using h0)
      obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₃ _ hTriK f0 (hf03.trans (zero_eq_zero_hom D))
      obtain ⟨x, hx⟩ := hμ_surj (u ≫ eqToHom hK2)
      have hu_eq : u = (x ≫ eqToHom hK1.symm) ≫ triK.mor₁ :=
        ((cancel_mono (eqToHom hK2)).mp (by simpa [μ, Category.assoc] using hx)).symm
      have hf0_zero : f0 = 0 := by
        have h12 := comp_distTriang_mor_zero₁₂ _ hTriK
        rw [hu, hu_eq, Category.assoc]
        exact ((congrArg (fun φ => (x ≫ eqToHom hK1.symm) ≫ φ) (h12.trans (zero_eq_zero_hom D))).trans comp_zero)
      exact (cancel_mono ((shiftFunctorZero _ ℤ).hom.app K1 ≫ eqToHom hK3.symm)).mp
        (by simpa [f0, Category.assoc] using hf0_zero)
    · have hTriKp := Triangle.shift_distinguished triK hTriK p
      refine subsingleton_of_forall_eq 0 fun f => ?_
      let f' : E ⟶ triK.obj₃⟦p⟧ := f ≫ (shiftFunctor _ p).map (eqToHom hK3.symm)
      have hf'3 : f' ≫ (triK⟦p⟧).mor₃ = 0 := by
        have hSub : Subsingleton (E ⟶ W⟦p + 1⟧) := hEW_hi (p + 1) (by omega)
        have h0 : (f' ≫ (triK⟦p⟧).mor₃) ≫
            (shiftFunctorAdd _ p 1).inv.app triK.obj₁ ≫ (shiftFunctor _ (p + 1)).map (eqToHom hK1) = 0 :=
          @Subsingleton.elim _ hSub _ 0
        exact (cancel_mono ((shiftFunctorAdd _ p 1).inv.app triK.obj₁ ≫ (shiftFunctor _ (p + 1)).map (eqToHom hK1))).mp
          (by simpa [Category.assoc] using h0)
      obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₃ _ hTriKp f' (hf'3.trans (zero_eq_zero_hom D))
      have hSub : Subsingleton (E ⟶ triK.obj₂⟦p⟧) := by rw [hK2]; exact hES3_hi p hp0
      have hu0 : u = 0 := @Subsingleton.elim _ hSub u 0
      have hf'0 : f' = 0 := by
        rw [hu, hu0]
        exact ((congrArg (fun φ => φ ≫ _) (zero_eq_zero_hom D)).trans zero_comp).trans (zero_eq_zero_hom D)
      exact (cancel_mono ((shiftFunctor _ p).map (eqToHom hK3.symm))).mp (by simpa [f'] using hf'0)
  -- Step 3: Left-mutate `K1` across `ℬ'₀ = ⟨O, T̃, Sw1, Sw6⟩` to get `L_{ℬ₀}(S3w1) ≅ (τ_ℛ ER).obj`!
  let B4_gens : Fin 4 → BoundedCoherentDerived D.X.X :=
    fun i => B0_def D hCore ⟨i.1, by omega⟩
  have hB0_exc : IsExceptionalCollection k (B0_def D hCore) := by
    have h66 := (theorem_1_1_part1 D hCore T sigmaStar P hGeom).2.2.2
    have hEq66 : ∀ i : Fin 6,
        Nat.iterate T.functor.obj (i.1 / 6) (B0_def D hCore ⟨i.1 % 6, Nat.mod_lt _ (by omega)⟩) = B0_def D hCore i :=
      fun i => by simp [Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2]
    refine ⟨fun i => by rw [← hEq66 i]; exact h66.1 ⟨i.1, by omega⟩,
      fun i j hij => by rw [← hEq66 i, ← hEq66 j]; exact h66.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij⟩
  have hB4_exc : IsExceptionalCollection k B4_gens :=
    ⟨fun i => hB0_exc.1 ⟨i.1, by omega⟩, fun i j hij => hB0_exc.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij⟩
  rcases P.bondal_rightAdmissible_of_exceptional B4_gens hB4_exc with ⟨hB4_adm⟩
  set B4 := triangulatedSpan (fun Y => ∃ i : Fin 4, Y = B4_gens i)
  set B0Span := triangulatedSpan (fun Y => ∃ i : Fin 6, Y = B0_def D hCore i)
  have hB4_le_B0 : B4 ≤ B0Span :=
    (triangulatedSpan_le_iff (T := B0Span)).mpr fun _ ⟨i, h⟩ =>
      h ▸ le_triangulatedSpan _ _ ⟨⟨i.1, by omega⟩, rfl⟩
  have hS2w1_le_B0 : triangulatedSpan (fun Y => Y = S2w1) ≤ B0Span :=
    (triangulatedSpan_le_iff (T := B0Span)).mpr fun _ h =>
      h ▸ le_triangulatedSpan _ _ ⟨4, rfl⟩
  -- `K1` is already right-orthogonal to `S2w1` AND `S2w6` (`Ext^•(S2w6, S3w1) = 0` and `Ext^•(S2w6, S2w1) = 0`)!
  have hS2w6_orth_K1 : ExtVanish (B0_def D hCore 5) K1 := by
    have hS2w6_S2w1 : ExtVanish (B0_def D hCore 5) W :=
      ((triangulatedSpan_le_iff (T := rightOrthAllShifts (B0_def D hCore 5))).mpr (by
        rintro _ rfl; exact hB0_exc.2 4 5 (by decide))) W hW_in_S2w1
    have hS2w6_S3w1 : ExtVanish (B0_def D hCore 5) S3w1 := by
      have hEq5 : B0_def D hCore 5 = namedObj D hCore P.cohAll T (.S6 2, 0) :=
        blockB0_tw_eq_namedObj D hCore T sigmaStar P 0 5
      have hEqS3 : S3w1 = namedObj D hCore P.cohAll T (.S1 3, 0) := by
        simp [S3w1, namedObj, irredObj, twistByInt_zero]
      rw [hEq5, hEqS3]; exact P.bbw_irr_ext_vanish _ _ prop_5_4_bbw_proof.2.2.1
    rw [← hK3]
    exact extVanish_third_right_of_distTriangle hTriK (by rwa [hK1]) (by rwa [hK2])
  -- Mutate `K1` across `B4`: `N' → K1 → L_{B4}(K1)` with `N' ∈ B4` and `L_{B4}(K1) ∈ B0Span^⊥`!
  set triB4 := leftMutationTriangle hB4_adm K1
  have hTriB4 := leftMutationTriangle_distinguished hB4_adm K1
  have hL_in_B0orth : @ObjectProperty.rightOrthogonal _ _ Preadditive.preadditiveHasZeroMorphisms B0Span triB4.obj₃ := by
    have hGen : ∀ i : Fin 6, ExtVanish (B0_def D hCore i) triB4.obj₃ := by
      intro i
      by_cases hi4 : i.1 < 4
      · have hMem : B4 (B0_def D hCore i) := le_triangulatedSpan _ _ ⟨⟨i.1, hi4⟩, rfl⟩
        intro n
        refine subsingleton_of_forall_eq 0 fun f => ?_
        let g : (B0_def D hCore i)⟦(-n)⟧ ⟶ triB4.obj₃ :=
          (shiftFunctor _ (-n)).map f ≫ (shiftFunctorCompIsoId _ n (-n) (by omega)).hom.app triB4.obj₃
        have hg : g = 0 := (leftMutationObj_mem_rightOrthogonal hB4_adm K1 g (B4.le_shift (-n) _ hMem)).trans (zero_eq_zero_hom D)
        exact (shiftFunctor _ (-n)).map_injective (by
          simpa using (cancel_mono ((shiftFunctorCompIsoId _ n (-n) (by omega)).hom.app triB4.obj₃)).mp (by simpa [g] using hg))
      · have hi45 : i = 4 ∨ i = 5 := by
          rcases i with ⟨iv, hilt⟩; dsimp at hi4
          have : iv = 4 ∨ iv = 5 := by omega
          rcases this with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hOrth1 : ExtVanish (B0_def D hCore i) triB4.obj₁ := by
          refine ((triangulatedSpan_le_iff (T := rightOrthAllShifts (B0_def D hCore i))).mpr ?_) triB4.obj₁
            (hB4_adm.rightAdj.obj K1).property
          rintro _ ⟨j, rfl⟩
          exact hB0_exc.2 ⟨j.1, by omega⟩ i (by change j.1 < i.1; omega)
        have hOrth2 : ExtVanish (B0_def D hCore i) K1 := by
          rcases hi45 with rfl | rfl
          · exact hS2w1_orth_K1
          · exact hS2w6_orth_K1
        exact extVanish_third_right_of_distTriangle hTriB4 hOrth1 hOrth2
    intro Y f hY
    have hV : ExtVanish Y triB4.obj₃ :=
      ((triangulatedSpan_le_iff (T := leftOrthAllShifts triB4.obj₃)).mpr (by rintro _ ⟨i, rfl⟩; exact hGen i)) Y hY
    have hf0 : f ≫ (shiftFunctorZero _ ℤ).inv.app triB4.obj₃ = 0 ≫ (shiftFunctorZero _ ℤ).inv.app triB4.obj₃ :=
      (((extVanish_iff_forall_eq_zero.mp hV) 0 _).trans (zero_eq_zero_hom D)).trans zero_comp.symm
    exact ((cancel_mono ((shiftFunctorZero _ ℤ).inv.app triB4.obj₃)).mp hf0).trans (zero_eq_zero_hom D)
  -- By octahedral property on `S3w1 → K1 → triB4.obj₃`, fiber lies in `B0Span`, so `triB4.obj₃ ≅ L_{B0}(S3w1) ≅ (τ_ℛ ER).obj`!
  letI := P12.octahedral_X
  let u12 : S3w1 ⟶ K1 := eqToHom hK2.symm ≫ triK.mor₂ ≫ eqToHom hK3
  let u23 : K1 ⟶ triB4.obj₃ := triB4.mor₂
  let tri12 : Triangle (BoundedCoherentDerived D.X.X) :=
    Triangle.mk u12 (eqToHom hK3.symm ≫ triK.mor₃) (-(triK.mor₁⟦(1 : ℤ)⟧' ≫ (shiftFunctor _ (1 : ℤ)).map (eqToHom hK2)))
  have hIso12 : triK.rotate ≅ tri12 :=
    Triangle.isoMk triK.rotate tri12 (eqToIso hK2) (eqToIso hK3) (Iso.refl _)
      (by simp [tri12, u12, Triangle.rotate, Category.assoc])
      (by simp [tri12, Triangle.rotate, Category.assoc])
      (by simp [tri12, Triangle.rotate, Preadditive.neg_comp, Preadditive.comp_neg])
  have hTri12 := isomorphic_distinguished _ (rot_of_distTriang triK hTriK) tri12 hIso12.symm
  have hTri23 := rot_of_distTriang triB4 hTriB4
  have hDist13 := distinguished_cocone_triangle (u12 ≫ u23)
  have hTri13 := hDist13.choose_spec.choose_spec.choose_spec
  rcases IsTriangulated.octahedron_axiom (rfl : u12 ≫ u23 = u12 ≫ u23) hTri12 hTri23 hTri13 with ⟨oct⟩
  have hZ13_B0 : B0Span hDist13.choose :=
    prop_of_distTriang _ oct.mem
      (B0Span.le_shift 1 _ (hS2w1_le_B0 _ (by rwa [hK1])))
      (B0Span.le_shift 1 _ (hB4_le_B0 _ (hB4_adm.rightAdj.obj K1).property))
  have hTriInv := inv_rot_of_distTriang _ hTri13
  rcases leftMutationObj_iso_of_distTriangle hB0 hTriInv rfl (B0Span.le_shift (-1) _ hZ13_B0) hL_in_B0orth with ⟨eL_B0⟩
  rcases leftMutationObj_iso_of_iso hB0 (T.counitIso.app S3w1) with ⟨eCounitLM⟩
  rcases hTauR ER with ⟨eTauE⟩
  have eFinal : triB4.obj₃ ≅ (tauR.functor.obj ER).obj := eL_B0 ≪≫ eCounitLM.symm ≪≫ eTauE.symm
  -- Step 4: `Ext^•(E, B4) = 0` (`prop_5_4_bbw_proof` + `prop_5_4_toGrT`) gives `Ext^p(E, K1) ≃ Ext^p(E, τ_ℛ E)`!
  have hE_orth_B4 : ExtVanish E triB4.obj₁ := by
    refine ((triangulatedSpan_le_iff (T := rightOrthAllShifts E)).mpr ?_) triB4.obj₁
      (hB4_adm.rightAdj.obj K1).property
    rintro _ ⟨i, rfl⟩
    change ExtVanish E (Nat.iterate T.functor.obj 0 (B0_def D hCore ⟨i.1, by omega⟩))
    rw [hE_eq, blockB0_tw_eq_namedObj D hCore T sigmaStar P 0 ⟨i.1, by omega⟩]
    fin_cases i
    · exact P.bbw_irr_ext_vanish _ _ (prop_5_4_bbw_proof.1 .O (by simp))
    · have hDomE : IsLP2Dominant (Combinatorics.mk 3 (-1) 0 0 0 0) :=
        isLP2Dominant_mk 3 (-1) 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
      have hDom0 : IsLP2Dominant (Combinatorics.mk 3 0 0 0 0 0) :=
        isLP2Dominant_mk 3 0 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
      have htw : twist (-1) (Combinatorics.mk 3 0 0 0 0 0) = Combinatorics.mk 3 (-1) 0 0 0 0 := by
        funext j; fin_cases j <;> simp [twist, Combinatorics.mk]
      rcases namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.S1 3, -1)
        (Combinatorics.mk 3 (-1) 0 0 0 0) rfl hDomE with ⟨eE⟩
      have hGr : extProfile (toGrT (Combinatorics.mk 3 0 0 0 0 0) (-1)) = some [] := prop_5_4_toGrT
      have hV := extVanish_irred_Ttilde_of_toGrT D hCore T sigmaStar P hGeom
        (Combinatorics.mk 3 0 0 0 0 0) hDom0 (-1) (by rw [htw]; exact hDomE) hGr
      exact extVanish_of_iso_left (eqToIso (pureCohObj_eq_of_eq (by
        show D.S_bundle (twist (-1) (Combinatorics.mk 3 0 0 0 0 0)) _ =
          D.S_bundle (Combinatorics.mk 3 (-1) 0 0 0 0) _
        congr 1) _ _) ≪≫ eE.symm) hV
    · exact P.bbw_irr_ext_vanish _ _ (prop_5_4_bbw_proof.1 (.S1 1) (by simp))
    · exact P.bbw_irr_ext_vanish _ _ (prop_5_4_bbw_proof.1 (.S6 1) (by simp))
  have hTransfer : ∀ p : ℤ, Nonempty ((ER ⟶ (tauR.functor.obj ER)⟦p⟧) ≃ₗ[k] (E ⟶ K1⟦p⟧)) := fun p => by
    have e1 := extEquiv_of_fullyFaithful (k := k) R.ι ER (tauR.functor.obj ER) p
    have e2 := extEquiv_of_isos (k := k) (Iso.refl E) eFinal.symm p
    have e3 := (extIsoRight_of_first_zero k hTriB4 hE_orth_B4 p).symm
    exact ⟨(e1.trans e2).trans e3⟩
  exact ⟨⟨(hTransfer (-1)).some.trans hK1_m1.some⟩,
    fun p hp => (hTransfer p).some.toEquiv.subsingleton_congr.mpr (hK1_other p hp)⟩

/-! ### 6. Theorem 5.5: Periodicity `τ_ℛ^6 F ≅ E[11]`, `τ_ℛ^6 E ≅ F[11]`, `𝕊_ℛ(E_k) ≅ E_{k+1}[-1]` -/

/-- Helper: `sigmaR` commutes with `tauR` on objects (`sigmaR(tauR A) ≅ tauR(sigmaR A)`),
proved from `sigmaStar(B0Span) = B0Span` and `sigmaStar ∘ T ≅ T ∘ sigmaStar`! -/
theorem sigmaR_comm_tauR_obj
    (hB0 : RightAdmissibleData (triangulatedSpan (fun Y => ∃ i : Fin 6, Y = B0_def D hCore i)))
    [HasZeroObject (R_def D hCore T).FullSubcategory]
    [HasShift (R_def D hCore T).FullSubcategory ℤ]
    [Preadditive (R_def D hCore T).FullSubcategory]
    [∀ n : ℤ, (shiftFunctor (R_def D hCore T).FullSubcategory n).Additive]
    [Pretriangulated (R_def D hCore T).FullSubcategory]
    [Linear k (R_def D hCore T).FullSubcategory]
    (tauR sigmaR : (R_def D hCore T).FullSubcategory ≌ (R_def D hCore T).FullSubcategory)
    (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    (hTauR : ∀ A : (R_def D hCore T).FullSubcategory,
      Nonempty ((tauR.functor.obj A).obj ≅ inducedPolarizationObj T hB0 A.obj))
    (hSigmaR : Nonempty (sigmaR.functor ⋙ (R_def D hCore T).ι ≅ (R_def D hCore T).ι ⋙ sigmaStar.functor))
    (A : (R_def D hCore T).FullSubcategory) :
    Nonempty (sigmaR.functor.obj (tauR.functor.obj A) ≅ tauR.functor.obj (sigmaR.functor.obj A)) := by
  let R := R_def D hCore T
  set B0Span := triangulatedSpan (fun Y => ∃ i : Fin 6, Y = B0_def D hCore i)
  have hB0_inv : IsAutoEquivInvariant sigmaStar B0Span :=
    (theorem_1_1_part1 D hCore T sigmaStar P hGeom).1
  rcases hSigmaR with ⟨eSig⟩
  rcases hTauR A with ⟨eTA⟩
  rcases hTauR (sigmaR.functor.obj A) with ⟨eTSA⟩
  -- Apply `sigmaStar.functor` to `leftMutationTriangle hB0 (T(A.obj))`!
  set tri := leftMutationTriangle hB0 (T.functor.obj A.obj)
  have hTri := leftMutationTriangle_distinguished hB0 (T.functor.obj A.obj)
  have hSigTri := sigmaStar.functor.map_distinguished tri hTri
  have hObj1 : B0Span (sigmaStar.functor.obj tri.obj₁) :=
    hB0_inv.1 _ (hB0.rightAdj.obj _).property
  have hObj3 : @ObjectProperty.rightOrthogonal _ _ Preadditive.preadditiveHasZeroMorphisms B0Span (sigmaStar.functor.obj tri.obj₃) := by
    intro Y f hY
    have hInvY : B0Span (sigmaStar.inverse.obj Y) := hB0_inv.2 Y hY
    have h0 : sigmaStar.inverse.map f ≫ (sigmaStar.unitIso.app tri.obj₃).inv = 0 :=
      (leftMutationObj_mem_rightOrthogonal hB0 (T.functor.obj A.obj)
        (sigmaStar.inverse.map f ≫ (sigmaStar.unitIso.app tri.obj₃).inv) hInvY).trans (zero_eq_zero_hom D)
    have h1 : sigmaStar.inverse.map f = 0 :=
      (cancel_mono (sigmaStar.unitIso.app tri.obj₃).inv).mp (h0.trans zero_comp.symm)
    have h2 := sigmaStar.inverse.map_injective (h1.trans (Functor.map_zero _ _ _).symm)
    exact h2.trans (zero_eq_zero_hom D)
  rcases leftMutationObj_iso_of_distTriangle hB0 hSigTri rfl hObj1 hObj3 with ⟨eLM1⟩
  rcases P.sigma_comm_T A.obj with ⟨eCommT⟩
  have eT_eq : sigmaStar.functor.obj (T.functor.obj A.obj) ≅ T.functor.obj (sigmaR.functor.obj A).obj :=
    eCommT ≪≫ T.functor.mapIso (eSig.app A).symm
  rcases leftMutationObj_iso_of_iso hB0 eT_eq with ⟨eLM2⟩
  have eObj : (sigmaR.functor.obj (tauR.functor.obj A)).obj ≅ (tauR.functor.obj (sigmaR.functor.obj A)).obj :=
    eSig.app (tauR.functor.obj A) ≪≫ sigmaStar.functor.mapIso eTA ≪≫ eLM1 ≪≫ eLM2 ≪≫ eTSA.symm
  exact ⟨R.ι.preimageIso eObj⟩

/-- Helper: `sigmaR` commutes with `functorPow tauR.functor m` on objects! -/
lemma sigmaR_comm_tauR_pow_obj
    (hB0 : RightAdmissibleData (triangulatedSpan (fun Y => ∃ i : Fin 6, Y = B0_def D hCore i)))
    [HasZeroObject (R_def D hCore T).FullSubcategory]
    [HasShift (R_def D hCore T).FullSubcategory ℤ]
    [Preadditive (R_def D hCore T).FullSubcategory]
    [∀ n : ℤ, (shiftFunctor (R_def D hCore T).FullSubcategory n).Additive]
    [Pretriangulated (R_def D hCore T).FullSubcategory]
    [Linear k (R_def D hCore T).FullSubcategory]
    (tauR sigmaR : (R_def D hCore T).FullSubcategory ≌ (R_def D hCore T).FullSubcategory)
    (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    (hTauR : ∀ A : (R_def D hCore T).FullSubcategory,
      Nonempty ((tauR.functor.obj A).obj ≅ inducedPolarizationObj T hB0 A.obj))
    (hSigmaR : Nonempty (sigmaR.functor ⋙ (R_def D hCore T).ι ≅ (R_def D hCore T).ι ⋙ sigmaStar.functor))
    (m : ℕ) (A : (R_def D hCore T).FullSubcategory) :
    Nonempty (sigmaR.functor.obj ((functorPow tauR.functor m).obj A) ≅
      (functorPow tauR.functor m).obj (sigmaR.functor.obj A)) := by
  induction m with
  | zero => exact ⟨Iso.refl _⟩
  | succ m ihm =>
    rcases sigmaR_comm_tauR_obj D hCore T sigmaStar hB0 tauR sigmaR P hGeom hTauR hSigmaR
      ((functorPow tauR.functor m).obj A) with ⟨e1⟩
    rcases ihm with ⟨e2⟩
    exact ⟨e1 ≪≫ tauR.functor.mapIso e2⟩

/-- Helper: `sigmaR` swaps `ER ↔ FR`! -/
lemma sigmaR_swap_ER_FR
    [HasZeroObject (R_def D hCore T).FullSubcategory]
    [HasShift (R_def D hCore T).FullSubcategory ℤ]
    [Preadditive (R_def D hCore T).FullSubcategory]
    [∀ n : ℤ, (shiftFunctor (R_def D hCore T).FullSubcategory n).Additive]
    [Pretriangulated (R_def D hCore T).FullSubcategory]
    [Linear k (R_def D hCore T).FullSubcategory]
    (sigmaR : (R_def D hCore T).FullSubcategory ≌ (R_def D hCore T).FullSubcategory)
    (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    (hSigmaR : Nonempty (sigmaR.functor ⋙ (R_def D hCore T).ι ≅ (R_def D hCore T).ι ⋙ sigmaStar.functor))
    (hE : R_def D hCore T (T.inverse.obj (pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1)))
    (hF : R_def D hCore T (T.inverse.obj (pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6))) :
    let ER : (R_def D hCore T).FullSubcategory := ⟨T.inverse.obj (pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1), hE⟩
    let FR : (R_def D hCore T).FullSubcategory := ⟨T.inverse.obj (pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6), hF⟩
    Nonempty (sigmaR.functor.obj ER ≅ FR) ∧ Nonempty (sigmaR.functor.obj FR ≅ ER) := by
  intro ER FR
  let R := R_def D hCore T
  rcases hSigmaR with ⟨eSig⟩
  -- `sigmaStar(T⁻¹ X) ≅ T⁻¹(sigmaStar X)` from `P.sigma_comm_T`!
  have hSigTinv : ∀ X : BoundedCoherentDerived D.X.X,
      Nonempty (sigmaStar.functor.obj (T.inverse.obj X) ≅ T.inverse.obj (sigmaStar.functor.obj X)) := fun X => by
    rcases P.sigma_comm_T (T.inverse.obj X) with ⟨e1⟩
    have e2 : T.functor.obj (sigmaStar.functor.obj (T.inverse.obj X)) ≅ sigmaStar.functor.obj X :=
      e1.symm ≪≫ sigmaStar.functor.mapIso (T.counitIso.app X)
    exact ⟨T.unitIso.app _ ≪≫ T.inverse.mapIso e2⟩
  have hSw1 : sigmaWeight (3 • fundWeight 0) = 3 • fundWeight 5 := by decide
  have hSw6 : sigmaWeight (3 • fundWeight 5) = 3 • fundWeight 0 := by decide
  have hS3_16 : Nonempty (sigmaStar.functor.obj (pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1) ≅
      pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6) := by
    have hCoh' : IsCoherent (D.S_bundle (sigmaWeight (3 • fundWeight 0)) (isLP2Dominant_sigma _ (isLP2Dominant_nsmul_omega1 3))) := by
      have hEq : D.S_bundle (sigmaWeight (3 • fundWeight 0)) (isLP2Dominant_sigma _ (isLP2Dominant_nsmul_omega1 3)) =
          D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3) := by congr 1
      rw [hEq]; exact hCore.cohS3w6
    rcases hGeom.2.2.2 (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3) hCore.cohS3w1 hCoh' with ⟨e⟩
    exact ⟨e ≪≫ eqToIso (pureCohObj_eq_of_eq (by congr 1) hCoh' hCore.cohS3w6)⟩
  have hS3_61 : Nonempty (sigmaStar.functor.obj (pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6) ≅
      pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1) := by
    have hCoh' : IsCoherent (D.S_bundle (sigmaWeight (3 • fundWeight 5)) (isLP2Dominant_sigma _ (isLP2Dominant_nsmul_omega6 3))) := by
      have hEq : D.S_bundle (sigmaWeight (3 • fundWeight 5)) (isLP2Dominant_sigma _ (isLP2Dominant_nsmul_omega6 3)) =
          D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3) := by congr 1
      rw [hEq]; exact hCore.cohS3w1
    rcases hGeom.2.2.2 (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3) hCore.cohS3w6 hCoh' with ⟨e⟩
    exact ⟨e ≪≫ eqToIso (pureCohObj_eq_of_eq (by congr 1) hCoh' hCore.cohS3w1)⟩
  constructor
  · rcases hSigTinv _ with ⟨eT⟩
    rcases hS3_16 with ⟨eS⟩
    exact ⟨R.ι.preimageIso (eSig.app ER ≪≫ eT ≪≫ T.inverse.mapIso eS)⟩
  · rcases hSigTinv _ with ⟨eT⟩
    rcases hS3_61 with ⟨eS⟩
    exact ⟨R.ι.preimageIso (eSig.app FR ≪≫ eT ≪≫ T.inverse.mapIso eS)⟩

/-- **Theorem 5.5 (Periodicity of `τ_ℛ` and Objectwise Serre Functor on `ℛ`):**
1. `τ_ℛ^6(F) ≅ E[11]`, `τ_ℛ^6(E) ≅ F[11]`, `τ_ℛ^{12}(E) ≅ E[22]`, `τ_ℛ^{12}(F) ≅ F[22]`;
2. `𝕊_ℛ(τ_ℛ^m E) ≅ (τ_ℛ^{m+1} E)[-1]` and `𝕊_ℛ(τ_ℛ^m F) ≅ (τ_ℛ^{m+1} F)[-1]` for all `m : ℕ`! -/
theorem theorem_5_5_periodicity
    (hN : RightAdmissibleData (N_def D hCore T))
    (hB0 : RightAdmissibleData (triangulatedSpan (fun Y => ∃ i : Fin 6, Y = B0_def D hCore i)))
    [HasZeroObject (R_def D hCore T).FullSubcategory]
    [HasShift (R_def D hCore T).FullSubcategory ℤ]
    [Preadditive (R_def D hCore T).FullSubcategory]
    [∀ n : ℤ, (shiftFunctor (R_def D hCore T).FullSubcategory n).Additive]
    [Pretriangulated (R_def D hCore T).FullSubcategory]
    [Linear k (R_def D hCore T).FullSubcategory]
    [(R_def D hCore T).ι.Additive] [(R_def D hCore T).ι.CommShift ℤ]
    [(R_def D hCore T).ι.IsTriangulated] [(R_def D hCore T).ι.Linear k]
    [HasFiniteBiproducts (R_def D hCore T).FullSubcategory]
    (tauR sigmaR : (R_def D hCore T).FullSubcategory ≌ (R_def D hCore T).FullSubcategory)
    [tauR.functor.Additive] [tauR.functor.CommShift ℤ] [tauR.functor.IsTriangulated] [tauR.functor.Linear k]
    [tauR.inverse.Additive] [tauR.inverse.CommShift ℤ] [tauR.inverse.IsTriangulated] [tauR.inverse.Linear k]
    [sigmaR.functor.Additive] [sigmaR.functor.CommShift ℤ] [sigmaR.functor.IsTriangulated] [sigmaR.functor.Linear k]
    (serreR : SerreFunctorData k (R_def D hCore T).FullSubcategory)
    [serreR.equiv.functor.Additive] [serreR.equiv.functor.CommShift ℤ] [serreR.equiv.functor.IsTriangulated] [serreR.equiv.functor.Linear k]
    [serreR.equiv.inverse.Additive] [serreR.equiv.inverse.CommShift ℤ] [serreR.equiv.inverse.IsTriangulated] [serreR.equiv.inverse.Linear k]
    (P12 : PrintedInputsThm12 D hCore T sigmaStar (tauR := tauR) (sigmaR := sigmaR) (serreR := serreR))
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    (hTauR : ∀ A : (R_def D hCore T).FullSubcategory,
      Nonempty ((tauR.functor.obj A).obj ≅ inducedPolarizationObj T hB0 A.obj))
    (hSigmaR : Nonempty (sigmaR.functor ⋙ (R_def D hCore T).ι ≅ (R_def D hCore T).ι ⋙ sigmaStar.functor))
    (hE : R_def D hCore T (T.inverse.obj (pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1)))
    (hF : R_def D hCore T (T.inverse.obj (pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6))) :
    let ER : (R_def D hCore T).FullSubcategory := ⟨T.inverse.obj (pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1), hE⟩
    let FR : (R_def D hCore T).FullSubcategory := ⟨T.inverse.obj (pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6), hF⟩
    Nonempty ((functorPow tauR.functor 6).obj FR ≅ ER⟦(11 : ℤ)⟧) ∧
    Nonempty ((functorPow tauR.functor 6).obj ER ≅ FR⟦(11 : ℤ)⟧) ∧
    Nonempty ((functorPow tauR.functor 12).obj ER ≅ ER⟦(22 : ℤ)⟧) ∧
    Nonempty ((functorPow tauR.functor 12).obj FR ≅ FR⟦(22 : ℤ)⟧) ∧
    (∀ m : ℕ, Nonempty (serreR.equiv.functor.obj ((functorPow tauR.functor m).obj ER) ≅
        ((functorPow tauR.functor (m + 1)).obj ER)⟦(-1 : ℤ)⟧)) ∧
    (∀ m : ℕ, Nonempty (serreR.equiv.functor.obj ((functorPow tauR.functor m).obj FR) ≅
        ((functorPow tauR.functor (m + 1)).obj FR)⟦(-1 : ℤ)⟧)) := by
  intro ER FR
  let P := P12.P11
  let R := R_def D hCore T
  have hC6_full := eq_5_4_C6_full_exceptional D hCore T sigmaStar hN hB0 tauR P P12.octahedral_X hGeom hTauR hE hF
  -- Step 1: Apply `tauR⁻¹` 3 times to `C6` to get `C6' = (τ⁻¹ F, F, τ⁻² E, τ F, τ⁻¹ E, E)`!
  let tauInv3 := (functorPowEquiv tauR 3).symm
  letI := functorPowEquiv_functor_additive tauR 3
  letI := functorPowEquiv_functor_linear (k := k) tauR 3
  letI := functorPowEquiv_functor_commShift tauR 3
  letI : tauInv3.functor.Additive := functorPowEquiv_inverse_additive tauR 3
  letI : tauInv3.functor.Linear k := functorPowEquiv_inverse_linear (k := k) tauR 3
  letI : tauInv3.functor.CommShift ℤ := functorPowEquiv_inverse_commShift tauR 3
  letI : tauInv3.functor.IsTriangulated := functorPowEquiv_inverse_isTriangulated tauR 3
  let C6 : Fin 6 → R.FullSubcategory :=
    ![ (functorPow tauR.functor 2).obj FR,
       (functorPow tauR.functor 3).obj FR,
       (functorPow tauR.functor 1).obj ER,
       (functorPow tauR.functor 4).obj FR,
       (functorPow tauR.functor 2).obj ER,
       (functorPow tauR.functor 3).obj ER ]
  let C6' : Fin 6 → R.FullSubcategory := fun i => tauInv3.functor.obj (C6 i)
  have hC6'_exc : IsExceptionalCollection k C6' :=
    ⟨fun i => isExceptional_of_equiv_cat (k := k) tauInv3 (hC6_full.1.1 i),
     fun i j hij n => (extEquiv_of_equiv (k := k) tauInv3 (C6 j) (C6 i) n).symm.toEquiv.subsingleton_congr.mpr
       (hC6_full.1.2 i j hij n)⟩
  have hC6'_full : ∀ X : R.FullSubcategory, triangulatedSpan (fun Y => ∃ i : Fin 6, Y = C6' i) X := by
    intro X
    set S' := triangulatedSpan (fun Y => ∃ i : Fin 6, Y = C6' i)
    haveI := preimageProp_isClosedUnderIsomorphisms tauInv3.functor S'
    haveI := preimageProp_isTriangulated tauInv3.functor S'
    have hPre : triangulatedSpan (fun Y => ∃ i : Fin 6, Y = C6 i) ≤ preimageProp tauInv3.functor S' :=
      (triangulatedSpan_le_iff (T := preimageProp tauInv3.functor S')).mpr (by
        rintro _ ⟨i, rfl⟩; exact le_triangulatedSpan _ _ ⟨i, rfl⟩)
    exact S'.prop_of_iso (tauInv3.counitIso.app X) (hPre _ (hC6_full.2 (tauInv3.inverse.obj X)))
  -- Split `C6'` into `A4 = ⟨C6' 0..3⟩` and `B2 = ⟨C6' 4, C6' 5⟩` (both right-admissible in `ℛ`!)
  let A4_gens : Fin 4 → R.FullSubcategory := fun i => C6' ⟨i.1, by omega⟩
  let B2_gens : Fin 2 → R.FullSubcategory := fun i => C6' ⟨i.1 + 4, by omega⟩
  set A4 := triangulatedSpan (fun Y => ∃ i : Fin 4, Y = A4_gens i)
  set B2 := triangulatedSpan (fun Y => ∃ i : Fin 2, Y = B2_gens i)
  -- Helper: any finite exceptional collection `G : Fin r → R.FullSubcategory` is right-admissible in `R`!
  have hAdmR : ∀ {r : ℕ} (G : Fin r → R.FullSubcategory), IsExceptionalCollection k G →
      Nonempty (RightAdmissibleData (triangulatedSpan (fun Y => ∃ i : Fin r, Y = G i))) := by
    intro r G hG
    have hGX : IsExceptionalCollection k (fun i => (G i).obj) :=
      ⟨fun i => by
          have h := hG.1 i
          refine ⟨?_, fun n hn => (extEquiv_of_fullyFaithful (k := k) R.ι (G i) (G i) n).symm.toEquiv.subsingleton_congr.mpr (h.2 n hn)⟩
          let e0 : ((G i).obj ⟶ (G i).obj) ≃ₗ[k] (G i ⟶ G i) :=
            { toFun := R.ι.preimage, invFun := R.ι.map
              left_inv := fun f => R.ι.map_preimage f
              right_inv := fun g => R.ι.preimage_map g
              map_add' := fun f g => R.ι.map_injective (by
                rw [Functor.map_add, R.ι.map_preimage, R.ι.map_preimage, R.ι.map_preimage])
              map_smul' := fun r f => R.ι.map_injective (by
                dsimp only [RingHom.id_apply]
                rw [Functor.map_smul, R.ι.map_preimage, R.ι.map_preimage]) }
          exact ⟨e0.trans h.1.some⟩,
       fun i j hij n => (extEquiv_of_fullyFaithful (k := k) R.ι (G j) (G i) n).symm.toEquiv.subsingleton_congr.mpr (hG.2 i j hij n)⟩
    rcases P.bondal_rightAdmissible_of_exceptional (fun i => (G i).obj) hGX with ⟨hGX_adm⟩
    set UX := triangulatedSpan (fun Y => ∃ i : Fin r, Y = (G i).obj)
    set UR := triangulatedSpan (fun Y => ∃ i : Fin r, Y = G i)
    have hUleR : UX ≤ R := (triangulatedSpan_le_iff (T := R)).mpr (by rintro _ ⟨i, rfl⟩; exact (G i).property)
    -- `UR A ↔ UX A.obj`: forward by `preimageProp R.ι UX`, backward by the same Q-lift!
    have hEquiv : ∀ A : R.FullSubcategory, UR A ↔ UX A.obj := by
      intro A
      constructor
      · intro hA
        haveI := preimageProp_isClosedUnderIsomorphisms R.ι UX
        haveI := preimageProp_isTriangulated R.ι UX
        exact ((triangulatedSpan_le_iff (T := preimageProp R.ι UX)).mpr (by rintro _ ⟨i, rfl⟩; exact le_triangulatedSpan _ _ ⟨i, rfl⟩)) A hA
      · intro hAX
        let Q : ObjectProperty (BoundedCoherentDerived D.X.X) := fun Y => ∃ hY : R Y, UR ⟨Y, hY⟩
        have hQ_iso : Q.IsClosedUnderIsomorphisms :=
          { of_iso := fun {X Y} e ⟨hX, hS⟩ =>
              ⟨R.prop_of_iso e hX,
                UR.prop_of_iso (R.ι.preimageIso (X := ⟨X, hX⟩) (Y := ⟨Y, R.prop_of_iso e hX⟩) e) hS⟩ }
        have hQ_zero : Q.ContainsZero :=
          { exists_zero := ⟨(0 : R.FullSubcategory).obj, R.ι.map_isZero (isZero_zero _),
              ⟨(0 : R.FullSubcategory).property, UR.prop_of_isZero (isZero_zero _)⟩⟩ }
        have hQ_shift : Q.IsStableUnderShift ℤ :=
          { isStableUnderShiftBy := fun n =>
              { le_shift := fun X ⟨hX, hS⟩ =>
                  hQ_iso.of_iso ((R.ι.commShiftIso n).app ⟨X, hX⟩)
                    (⟨(⟨X, hX⟩⟦n⟧ : R.FullSubcategory).property, UR.le_shift n _ hS⟩ : Q _) } }
        have hQ_tri2 : Q.IsTriangulatedClosed₂ :=
          ObjectProperty.IsTriangulatedClosed₂.mk' fun tri hTri ⟨h1, hS1⟩ ⟨h3, hS3⟩ => by
            have h2R : R tri.obj₂ := prop_of_distTriang tri hTri h1 h3
            let f3 : (⟨tri.obj₃, h3⟩ : R.FullSubcategory) ⟶ (⟨tri.obj₁, h1⟩ : R.FullSubcategory)⟦(1 : ℤ)⟧ :=
              R.ι.preimage (tri.mor₃ ≫ ((R.ι.commShiftIso 1).app ⟨tri.obj₁, h1⟩).inv)
            have hDm := distinguished_cocone_triangle f3
            let T_Dm : Triangle R.FullSubcategory :=
              Triangle.mk f3 hDm.choose_spec.choose hDm.choose_spec.choose_spec.choose
            have hT_Dm : T_Dm ∈ distTriang R.FullSubcategory := hDm.choose_spec.choose_spec.choose_spec
            have hMapDm := R.ι.map_distinguished T_Dm hT_Dm
            have hRot2 := rot_of_distTriang _ (rot_of_distTriang tri hTri)
            have hComm : (R.ι.mapTriangle.obj T_Dm).mor₁ ≫ ((R.ι.commShiftIso 1).app ⟨tri.obj₁, h1⟩).hom =
                𝟙 tri.obj₃ ≫ tri.rotate.rotate.mor₁ := by
              dsimp only [Functor.mapTriangle_obj, Triangle.rotate, Triangle.mk, T_Dm, f3]
              rw [R.ι.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
            obtain ⟨u, hu₁, hu₂⟩ := complete_distinguished_triangle_morphism _ _ hMapDm hRot2
              (𝟙 tri.obj₃) (((R.ι.commShiftIso 1).app ⟨tri.obj₁, h1⟩).hom) hComm
            let φ : R.ι.mapTriangle.obj T_Dm ⟶ tri.rotate.rotate := ⟨𝟙 _, _, u, hComm, hu₁, hu₂⟩
            have hIsoU : IsIso φ.hom₃ := isIso₃_of_isIso₁₂ φ hMapDm hRot2 (by change IsIso (𝟙 _); infer_instance)
              (by change IsIso (((R.ι.commShiftIso 1).app ⟨tri.obj₁, h1⟩).hom); infer_instance)
            have eShift : T_Dm.obj₃.obj ≅ tri.obj₂⟦(1 : ℤ)⟧ := @asIso _ _ _ _ u hIsoU
            have hTDm3 : UR T_Dm.obj₃ := prop_of_distTriang (P := UR) T_Dm.rotate (rot_of_distTriang T_Dm hT_Dm)
              (UR.le_shift 1 _ hS1) (UR.le_shift 1 _ hS3)
            have eFinal : (T_Dm.obj₃⟦(-1 : ℤ)⟧).obj ≅ tri.obj₂ :=
              (R.ι.commShiftIso (-1 : ℤ)).app T_Dm.obj₃ ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso eShift ≪≫
                (shiftFunctorCompIsoId _ 1 (-1) (by omega)).app tri.obj₂
            exact ⟨h2R, UR.prop_of_iso
              (R.ι.preimageIso (X := T_Dm.obj₃⟦(-1 : ℤ)⟧) (Y := ⟨tri.obj₂, h2R⟩) eFinal) (UR.le_shift (-1) _ hTDm3)⟩
        have hQ_tri : Q.IsTriangulated := {}
        exact ((triangulatedSpan_le_iff (T := Q)).mpr (by rintro _ ⟨i, rfl⟩; exact ⟨(G i).property, le_triangulatedSpan _ _ ⟨i, rfl⟩⟩) A.obj hAX).2
    exact ⟨rightAdmissible_restrict_R D hCore T hGX_adm hUleR hEquiv⟩
  rcases hAdmR A4_gens ⟨fun i => hC6'_exc.1 ⟨i.1, by omega⟩, fun i j hij => hC6'_exc.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij⟩ with ⟨hA4_adm⟩
  rcases hAdmR B2_gens ⟨fun i => hC6'_exc.1 ⟨i.1 + 4, by omega⟩, fun i j hij => hC6'_exc.2 ⟨i.1 + 4, by omega⟩ ⟨j.1 + 4, by omega⟩ (Nat.add_lt_add_right hij 4)⟩ with ⟨hB2_adm⟩
  -- Step 2: Check `Z := τ_ℛ⁵ FR` satisfies `Ext^•(Z, A4) = 0`, `Ext^{11}(Z, C6' 4) ≃ k`, `Ext^{10}(Z, C6' 5) ≃ k`!
  set Z := (functorPow tauR.functor 5).obj FR
  -- Helper: `(Z ⟶ (C6' i)⟦p⟧) ≃ ((functorPow tauR.functor 8).obj FR ⟶ (C6 i)⟦p⟧)` via `tauR^3`!
  have hZ_C6' : ∀ (i : Fin 6) (p : ℤ),
      Nonempty ((Z ⟶ (C6' i)⟦p⟧) ≃ₗ[k] ((functorPow tauR.functor 8).obj FR ⟶ (C6 i)⟦p⟧)) := fun i p => by
    have e1 := extEquiv_of_equiv (k := k) (functorPowEquiv tauR 3) Z (C6' i) p
    have eL : (functorPowEquiv tauR 3).functor.obj Z ≅ (functorPow tauR.functor 8).obj FR := by
      rw [functorPowEquiv_functor]
      exact ((functorPow_add_iso tauR.functor 5 3).app FR).symm
    have eR : (functorPowEquiv tauR 3).functor.obj (C6' i) ≅ C6 i :=
      (functorPowEquiv tauR 3).counitIso.app (C6 i)
    exact ⟨e1.trans (extEquiv_of_isos (k := k) eL eR p)⟩
  -- Helper: shift exponent difference `(functorPow tauR.functor (a + b) X ⟶ functorPow tauR.functor b Y [p]) ≃ (functorPow tauR.functor a X ⟶ Y [p])`!
  have hPowCancel : ∀ (a b : ℕ) (X Y : R.FullSubcategory) (p : ℤ),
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
  have hTab4 := prop_5_3_ext_table D hCore T sigmaStar hN hB0 tauR P P12.octahedral_X hTauR hE hF 4
  have hTab5 := prop_5_3_ext_table D hCore T sigmaStar hN hB0 tauR P P12.octahedral_X hTauR hE hF 5
  have hTab6 := prop_5_3_ext_table D hCore T sigmaStar hN hB0 tauR P P12.octahedral_X hTauR hE hF 6
  have hTab7 := prop_5_3_ext_table D hCore T sigmaStar hN hB0 tauR P P12.octahedral_X hTauR hE hF 7
  -- `Z ∈ ^⊥ A4`!
  have hZ_orth_A4 : @ObjectProperty.leftOrthogonal _ _ Preadditive.preadditiveHasZeroMorphisms A4 Z := by
    have hGen : ∀ i : Fin 4, ExtVanish Z (A4_gens i) := by
      intro i p
      refine (hZ_C6' ⟨i.1, by omega⟩ p).some.toEquiv.subsingleton_congr.mpr ?_
      fin_cases i
      · exact (hPowCancel 6 2 FR FR p).some.toEquiv.subsingleton_congr.mpr (hTab6.1.2 p)
      · exact (hPowCancel 5 3 FR FR p).some.toEquiv.subsingleton_congr.mpr (hTab5.1.2 p)
      · exact (hPowCancel 7 1 FR ER p).some.toEquiv.subsingleton_congr.mpr (hTab7.2.1 p)
      · exact (hPowCancel 4 4 FR FR p).some.toEquiv.subsingleton_congr.mpr (hTab4.1.2 p)
    intro Y f hY
    have hV : ExtVanish Z Y :=
      ((triangulatedSpan_le_iff (T := rightOrthAllShifts Z)).mpr (by rintro _ ⟨i, rfl⟩; exact hGen i)) Y hY
    have hf0 : f ≫ (shiftFunctorZero _ ℤ).inv.app Y =
        @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ Preadditive.preadditiveHasZeroMorphisms _ _)) :=
      (extVanish_iff_forall_eq_zero.mp hV) 0 _
    have hZeroR : ∀ {U V : R.FullSubcategory} {z1 z2 : HasZeroMorphisms R.FullSubcategory},
        @OfNat.ofNat (U ⟶ V) 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ z1 U V)) =
        @OfNat.ofNat (U ⟶ V) 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ z2 U V)) := fun {U V z1 z2} => by
      cases Subsingleton.elim z1 z2; rfl
    exact ((cancel_mono ((shiftFunctorZero _ ℤ).inv.app Y)).mp
      ((hf0.trans hZeroR).trans zero_comp.symm)).trans hZeroR
  -- Hence `Z ∈ B2 = ⟨C6' 4, C6' 5⟩` by `leftOrth_eq_rightBlock_of_sod`!
  have hZ_in_B2 : B2 Z := by
    have hOrthAB : ∀ X Y : R.FullSubcategory, A4 X → B2 Y → ExtVanish Y X := by
      intro X Y hX hY
      refine ((triangulatedSpan_le_iff (T := leftOrthAllShifts X)).mpr ?_) Y hY
      rintro _ ⟨j, rfl⟩
      refine ((triangulatedSpan_le_iff (T := rightOrthAllShifts (B2_gens j))).mpr ?_) X hX
      rintro _ ⟨i, rfl⟩
      exact hC6'_exc.2 ⟨i.1, by omega⟩ ⟨j.1 + 4, by omega⟩ (by simp [Fin.lt_def]; omega)
    have hFullAB : ∀ X : R.FullSubcategory, triangulatedSpan (fun Y => A4 Y ∨ B2 Y) X := by
      intro X
      have hSub : (fun Y => ∃ i : Fin 6, Y = C6' i) ≤ triangulatedSpan (fun Y => A4 Y ∨ B2 Y) := by
        rintro _ ⟨i, rfl⟩
        by_cases hi4 : i.1 < 4
        · exact le_triangulatedSpan _ _ (Or.inl (le_triangulatedSpan _ _ ⟨⟨i.1, hi4⟩, rfl⟩))
        · exact le_triangulatedSpan _ _ (Or.inr (le_triangulatedSpan _ _ ⟨⟨i.1 - 4, by omega⟩, by
            dsimp [B2_gens]; congr 1; ext; dsimp; omega⟩))
      exact ((triangulatedSpan_le_iff (T := triangulatedSpan _)).mpr hSub) X (hC6'_full X)
    exact leftOrth_eq_rightBlock_of_sod hA4_adm hB2_adm hOrthAB hFullAB Z hZ_orth_A4
  -- Step 3: Apply generic `[Gab72]` (`P12.gabriel_A2_R`) to `A := C6' 4` (`≅ τ⁻¹ E`), `B := C6' 5` (`≅ E`)!
  set A_obj := C6' 4
  set B_obj := C6' 5
  have hB_iso_E : B_obj ≅ ER := by
    have hEq : C6 5 = (functorPowEquiv tauR 3).functor.obj ER := by
      rw [functorPowEquiv_functor]; rfl
    change tauInv3.functor.obj (C6 5) ≅ ER
    rw [hEq]; exact (functorPowEquiv tauR 3).unitIso.symm.app ER
  have hTauA_iso_B : tauR.functor.obj A_obj ≅ B_obj := by
    have hC6_4 : C6 4 = (functorPow tauR.functor 2).obj ER := rfl
    have hC6_5 : C6 5 = tauR.functor.obj (C6 4) := rfl
    -- `tauR (tauInv3 (C6 4)) ≅ tauInv3 (tauR (C6 4)) = tauInv3 (C6 5)`!
    have hComm : tauR.functor.obj (tauInv3.functor.obj (C6 4)) ≅ tauInv3.functor.obj (tauR.functor.obj (C6 4)) := by
      apply (functorPowEquiv tauR 3).functor.preimageIso
      rw [functorPowEquiv_functor]
      let e1 : (functorPow tauR.functor 3).obj (tauR.functor.obj (tauInv3.functor.obj (C6 4))) ≅
          tauR.functor.obj ((functorPow tauR.functor 3).obj (tauInv3.functor.obj (C6 4))) :=
        ((functorPow_comm_self tauR.functor 3).app _).symm
      let e2 : (functorPow tauR.functor 3).obj (tauInv3.functor.obj (C6 4)) ≅ C6 4 := by
        rw [← functorPowEquiv_functor]; exact (functorPowEquiv tauR 3).counitIso.app (C6 4)
      let e3 : (functorPow tauR.functor 3).obj (tauInv3.functor.obj (tauR.functor.obj (C6 4))) ≅
          tauR.functor.obj (C6 4) := by
        rw [← functorPowEquiv_functor]; exact (functorPowEquiv tauR 3).counitIso.app (tauR.functor.obj (C6 4))
      exact e1 ≪≫ tauR.functor.mapIso e2 ≪≫ e3.symm
    exact hComm
  -- `Ext^•(A_obj, B_obj) ≃ Ext^•(ER, tauR ER) = k[+1]` (Prop 5.4)!
  have hProp54 := prop_5_4_adjacent_ext D hCore T sigmaStar hN hB0 tauR sigmaR serreR P12 hGeom hTauR hE
  have hAB_equiv : ∀ p : ℤ, Nonempty ((A_obj ⟶ B_obj⟦p⟧) ≃ₗ[k] (ER ⟶ (tauR.functor.obj ER)⟦p⟧)) := fun p => by
    have e1 := extEquiv_of_equiv (k := k) tauR A_obj B_obj p
    have e2 := extEquiv_of_isos (k := k) (hTauA_iso_B ≪≫ hB_iso_E) (tauR.functor.mapIso hB_iso_E) p
    exact ⟨e1.trans e2⟩
  have hAB_m1 : Nonempty ((A_obj ⟶ B_obj⟦(-1 : ℤ)⟧) ≃ₗ[k] k) :=
    ⟨(hAB_equiv (-1)).some.trans hProp54.1.some⟩
  have hAB_other : ∀ p : ℤ, p ≠ -1 → Subsingleton (A_obj ⟶ B_obj⟦p⟧) := fun p hp =>
    (hAB_equiv p).some.toEquiv.subsingleton_congr.mpr (hProp54.2 p hp)
  -- `Ext^{11}(Z, A_obj) ≃ k` and `Ext^{10}(Z, B_obj) ≃ k`!
  have hZA_11 : Nonempty ((Z ⟶ A_obj⟦(11 : ℤ)⟧) ≃ₗ[k] k) :=
    ⟨((hZ_C6' 4 11).some.trans (hPowCancel 6 2 FR ER 11).some).trans hTab6.2.1.1.some⟩
  have hZB_10 : Nonempty ((Z ⟶ B_obj⟦(10 : ℤ)⟧) ≃ₗ[k] k) :=
    ⟨((hZ_C6' 5 10).some.trans (hPowCancel 5 3 FR ER 10).some).trans hTab5.2.1.1.some⟩
  -- Build cone `triC : A_obj →[f] B_obj⟦-1⟧ → C → A_obj[1]` of nonzero `f : A_obj ⟶ B_obj⟦-1⟧`
  let f_ab : A_obj ⟶ B_obj⟦(-1 : ℤ)⟧ := hAB_m1.some.symm 1
  have hf_ne : f_ab ≠ @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ Preadditive.preadditiveHasZeroMorphisms _ _)) :=
    fun h0 => one_ne_zero (α := k) (by
      have hadd : f_ab + f_ab = f_ab := (congrArg (fun x => f_ab + x) h0).trans (add_zero f_ab)
      have h1 : hAB_m1.some (f_ab + f_ab) = hAB_m1.some f_ab := congrArg hAB_m1.some hadd
      rw [LinearEquiv.map_add, LinearEquiv.apply_symm_apply] at h1
      simpa using congrArg (fun x : k => x - 1) h1)
  have hDistC := distinguished_cocone_triangle f_ab
  let triC : Triangle R.FullSubcategory :=
    Triangle.mk f_ab hDistC.choose_spec.choose hDistC.choose_spec.choose_spec.choose
  have hTriC : triC ∈ distTriang R.FullSubcategory := hDistC.choose_spec.choose_spec.choose_spec
  -- Show `Ext^•(triC.obj₃, B_obj) = 0` via `ExtVanish triC.obj₃ (B_obj⟦-1⟧)`!
  -- In `triC.rotate : B_obj⟦-1⟧ → C → A_obj⟦1⟧ →[-f_ab[1]] B_obj`, testing against `W := B_obj⟦-1⟧`:
  -- `Ext^p(B_obj⟦-1⟧, B_obj⟦-1⟧) = 0` for `p ≠ 0`, `Ext^p(A_obj⟦1⟧, B_obj⟦-1⟧) = 0` for `p ≠ 1`,
  -- and `g ↦ (-f_ab⟦1⟧') ≫ g⟦1⟧'` sends `𝟙 ↦ -f_ab⟦1⟧' ≠ 0` between two 1-dim `k`-spaces!
  have hC_orth_B : ExtVanish triC.obj₃ B_obj := by
    have hRotC := rot_of_distTriang triC hTriC
    have hB_exc : IsExceptional k B_obj := hC6'_exc.1 5
    let W := B_obj⟦(-1 : ℤ)⟧
    have hA_p : ∀ p : ℤ, p ≠ 0 → Subsingleton (triC.rotate.obj₁ ⟶ W⟦p⟧) := by
      intro p hp
      refine subsingleton_of_forall_eq 0 fun g => ?_
      have hSub := hB_exc.2 p hp
      let g' : B_obj ⟶ B_obj⟦p⟧ :=
        (shiftFunctorCompIsoId _ (-1) 1 (by omega)).inv.app B_obj ≫
        (shiftFunctor _ (1 : ℤ)).map (g ≫ (shiftFunctorAdd' _ (-1) p (p - 1) (by omega)).inv.app B_obj) ≫
        (shiftFunctorAdd' _ (p - 1) 1 p (by omega)).inv.app B_obj
      have hg' : g' = 0 := @Subsingleton.elim _ hSub g' 0
      have h1 : (shiftFunctor _ (1 : ℤ)).map (g ≫ (shiftFunctorAdd' _ (-1) p (p - 1) (by omega)).inv.app B_obj) = 0 :=
        (cancel_mono ((shiftFunctorAdd' _ (p - 1) 1 p (by omega)).inv.app B_obj)).mp
          ((cancel_epi ((shiftFunctorCompIsoId _ (-1) 1 (by omega)).inv.app B_obj)).mp
            (by simpa [g', Category.assoc] using hg'))
      have h2 : g ≫ (shiftFunctorAdd' _ (-1) p (p - 1) (by omega)).inv.app B_obj = 0 :=
        (shiftFunctor _ (1 : ℤ)).map_injective (by simpa using h1)
      exact (cancel_mono ((shiftFunctorAdd' _ (-1) p (p - 1) (by omega)).inv.app B_obj)).mp (by simpa using h2)
    have hC_p : ∀ p : ℤ, p ≠ 1 → Subsingleton (triC.rotate.obj₃ ⟶ W⟦p⟧) := by
      intro p hp
      refine subsingleton_of_forall_eq 0 fun g => ?_
      have hSub := hAB_other (p - 2) (by omega)
      let g' : A_obj ⟶ B_obj⟦p - 2⟧ :=
        (shiftFunctorCompIsoId _ 1 (-1) (by omega)).inv.app A_obj ≫
        (shiftFunctor _ (-1 : ℤ)).map (g ≫ (shiftFunctorAdd' _ (-1) p (p - 1) (by omega)).inv.app B_obj) ≫
        (shiftFunctorAdd' _ (p - 1) (-1) (p - 2) (by omega)).inv.app B_obj
      have hg' : g' = 0 := @Subsingleton.elim _ hSub g' 0
      have h1 : (shiftFunctor _ (-1 : ℤ)).map (g ≫ (shiftFunctorAdd' _ (-1) p (p - 1) (by omega)).inv.app B_obj) ≫
          (shiftFunctorAdd' _ (p - 1) (-1) (p - 2) (by omega)).inv.app B_obj = 0 :=
        (cancel_epi ((shiftFunctorCompIsoId _ 1 (-1) (by omega)).inv.app A_obj)).mp
          (by simpa [g', Category.assoc] using hg')
      have h2 : (shiftFunctor _ (-1 : ℤ)).map (g ≫ (shiftFunctorAdd' _ (-1) p (p - 1) (by omega)).inv.app B_obj) = 0 :=
        (cancel_mono ((shiftFunctorAdd' _ (p - 1) (-1) (p - 2) (by omega)).inv.app B_obj)).mp (by simpa using h1)
      have h3 : g ≫ (shiftFunctorAdd' _ (-1) p (p - 1) (by omega)).inv.app B_obj = 0 :=
        (shiftFunctor _ (-1 : ℤ)).map_injective (by simpa using h2)
      exact (cancel_mono ((shiftFunctorAdd' _ (-1) p (p - 1) (by omega)).inv.app B_obj)).mp (by simpa using h3)
    -- Pure-unit proof that `g ↦ triC.rotate.mor₃ ≫ g⟦1⟧'` is bijective (NO `shiftFunctor.Linear` needed!):
    -- `triC.rotate.mor₃ ≫ g⟦1⟧' = -(f_ab ≫ g)⟦1⟧'`, and `g ↦ f_ab ≫ g` is bijective because
    -- every nonzero `g ∈ End(B_obj⟦-1⟧)` is a shift of an invertible scalar `r • 𝟙 B_obj`!
    have hConn : Function.Bijective (fun g : triC.rotate.obj₁ ⟶ W => triC.rotate.mor₃ ≫ g⟦(1 : ℤ)⟧') := by
      have hZeroR : ∀ {U V : R.FullSubcategory} {z1 z2 : HasZeroMorphisms R.FullSubcategory},
          @OfNat.ofNat (U ⟶ V) 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ z1 U V)) =
          @OfNat.ofNat (U ⟶ V) 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ z2 U V)) := fun {U V z1 z2} => by
        cases Subsingleton.elim z1 z2; rfl
      have hEqMor : ∀ g : W ⟶ W, triC.rotate.mor₃ ≫ g⟦(1 : ℤ)⟧' = -((f_ab ≫ g)⟦(1 : ℤ)⟧') := fun g => by
        dsimp only [Triangle.rotate, triC, Triangle.mk]
        rw [Preadditive.neg_comp, ← Functor.map_comp]
      constructor
      · intro g₁ g₂ hEq
        apply sub_eq_zero.mp
        have hEq' : (f_ab ≫ g₁)⟦(1 : ℤ)⟧' = (f_ab ≫ g₂)⟦(1 : ℤ)⟧' :=
          neg_injective ((hEqMor g₁).symm.trans (hEq.trans (hEqMor g₂)))
        have hfgEq : f_ab ≫ g₁ = f_ab ≫ g₂ :=
          (shiftFunctor R.FullSubcategory (1 : ℤ)).map_injective hEq'
        have hfg : f_ab ≫ (g₁ - g₂) =
            @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ Preadditive.preadditiveHasZeroMorphisms _ _)) := by
          rw [Preadditive.comp_sub, hfgEq, sub_self]
        -- Lift `g₁ - g₂ : B_obj⟦-1⟧ ⟶ B_obj⟦-1⟧` to `g₀ : B_obj ⟶ B_obj`; if `g₀ ≠ 0`, `g₀ = r • 𝟙 B_obj` is an iso!
        let g₀ : B_obj ⟶ B_obj := (shiftFunctor R.FullSubcategory (-1 : ℤ)).preimage (g₁ - g₂)
        have hg₀_map : g₀⟦(-1 : ℤ)⟧' = g₁ - g₂ := (shiftFunctor R.FullSubcategory (-1 : ℤ)).map_preimage (g₁ - g₂)
        rcases hB_exc.1 with ⟨eEnd⟩
        obtain ⟨eNorm, hNorm1, hNormEq⟩ := normalizedEndEquiv eEnd
        set r : k := eNorm g₀
        have hg₀_eq : g₀ = r • 𝟙 B_obj := hNormEq g₀
        by_cases hr : r = 0
        · rw [hr, zero_smul] at hg₀_eq
          rw [← hg₀_map, hg₀_eq]
          exact ((congrArg (shiftFunctor R.FullSubcategory (-1 : ℤ)).map
              (hZeroR (z1 := Preadditive.preadditiveHasZeroMorphisms))).trans
            (Functor.map_zero (shiftFunctor R.FullSubcategory (-1 : ℤ)) _ _)).trans
            (hZeroR (z2 := Preadditive.preadditiveHasZeroMorphisms))
        · exfalso
          have hInv : g₀ ≫ (r⁻¹ • 𝟙 B_obj) = 𝟙 B_obj := by
            rw [hg₀_eq, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
              mul_inv_cancel₀ hr, one_smul]
          have hInvW : (g₁ - g₂) ≫ (r⁻¹ • 𝟙 B_obj)⟦(-1 : ℤ)⟧' = 𝟙 W := by
            rw [← hg₀_map, ← Functor.map_comp, hInv, (shiftFunctor R.FullSubcategory (-1 : ℤ)).map_id]
          have hf0 : f_ab =
              @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ Preadditive.preadditiveHasZeroMorphisms _ _)) := by
            have hstep := congrArg (fun φ => φ ≫ (r⁻¹ • 𝟙 B_obj)⟦(-1 : ℤ)⟧') hfg
            rw [Category.assoc, hInvW, Category.comp_id] at hstep
            letI : HasZeroMorphisms R.FullSubcategory := Preadditive.preadditiveHasZeroMorphisms
            exact hstep.trans Limits.zero_comp
          exact hf_ne hf0
      · intro y
        let h0 : A_obj ⟶ W := (shiftFunctor R.FullSubcategory (1 : ℤ)).preimage (-y)
        have hh0 : h0⟦(1 : ℤ)⟧' = -y := (shiftFunctor R.FullSubcategory (1 : ℤ)).map_preimage (-y)
        let r : k := hAB_m1.some h0
        have hr_eq : f_ab ≫ (r • 𝟙 W) = h0 := by
          rw [Linear.comp_smul, Category.comp_id]
          apply hAB_m1.some.injective
          have h1 : hAB_m1.some f_ab = 1 := LinearEquiv.apply_symm_apply hAB_m1.some 1
          rw [map_smul, h1, smul_eq_mul, mul_one]
        refine ⟨r • 𝟙 W, ?_⟩
        change triC.rotate.mor₃ ≫ (r • 𝟙 W)⟦(1 : ℤ)⟧' = y
        rw [hEqMor, hr_eq, hh0, neg_neg]
    have hV_W : ExtVanish triC.obj₃ W := extVanish_left_of_connecting_bijective hRotC hA_p hC_p hConn
    exact extVanish_of_iso_right ((shiftFunctorCompIsoId _ (-1) 1 (by omega)).app B_obj)
      (extVanish_shift_right 1 hV_W)
  -- Apply `P12.gabriel_A2_R` to exceptional `Z ∈ B2 = ⟨A_obj, B_obj⟩`!
  have hZ_exc : IsExceptional k Z := by
    letI := functorPowEquiv_functor_additive tauR 5
    letI := functorPowEquiv_functor_linear (k := k) tauR 5
    letI := functorPowEquiv_functor_commShift tauR 5
    have hFR_exc : IsExceptional k FR := by
      apply isExceptional_of_fullyFaithful (k := k) R.ι
      have hF_eq : R.ι.obj FR = namedObj D hCore P.cohAll T (.S6 3, -1) := by
        simp [FR, namedObj, irredObj, twistByInt_neg_one]
      rw [hF_eq]; exact P.bbw_irr_exceptional (.S6 3, -1) (Or.inr ⟨3, by omega, by omega, Or.inr rfl⟩)
    change IsExceptional k ((functorPow tauR.functor 5).obj FR)
    rw [← functorPowEquiv_functor tauR 5]
    exact isExceptional_of_equiv_cat (k := k) (functorPowEquiv tauR 5) hFR_exc
  have hZ_span : triangulatedSpan (fun Y => Y = A_obj ∨ Y = B_obj) Z := by
    refine ((triangulatedSpan_le_iff (T := triangulatedSpan _)).mpr ?_) Z hZ_in_B2
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact le_triangulatedSpan _ _ (Or.inl rfl)
    · exact le_triangulatedSpan _ _ (Or.inr rfl)
  obtain ⟨n, hZn⟩ := (P12.gabriel_A2_R A_obj B_obj (-1) (hC6'_exc.1 4) (hC6'_exc.1 5)
    (hC6'_exc.2 4 5 (by decide)) hAB_m1 hAB_other triC hTriC rfl rfl hf_ne).2 Z hZ_span hZ_exc
  -- Eliminate `B_obj⟦n⟧` (using `Ext^{11}(Z, A_obj) ≃ k` vs `Ext^•(B_obj, A_obj) = 0`)
  -- and `triC.obj₃⟦n⟧` (using `Ext^{10}(Z, B_obj) ≃ k` vs `Ext^•(triC.obj₃, B_obj) = 0`)!
  have hZ_iso_A : Nonempty (Z ≅ A_obj⟦(11 : ℤ)⟧) := by
    rcases hZn with hA | hB | hC
    · rcases hA with ⟨eA⟩
      -- `Z ≅ A_obj⟦n⟧` and `Ext^{11}(Z, A_obj) ≃ k` forces `n = 11`!
      have hn : n = 11 := by
        by_contra hne
        have hSub : Subsingleton (A_obj ⟶ A_obj⟦11 - n⟧) := (hC6'_exc.1 4).2 (11 - n) (by omega)
        -- `Z ⟶ A_obj⟦11⟧` is `Subsingleton`, contradicting `hZA_11`!
        have hSubZ : Subsingleton (Z ⟶ A_obj⟦(11 : ℤ)⟧) := by
          refine subsingleton_of_forall_eq 0 fun f => ?_
          let f' : A_obj ⟶ A_obj⟦11 - n⟧ :=
            (shiftFunctorCompIsoId _ n (-n) (by omega)).inv.app A_obj ≫
            (shiftFunctor _ (-n)).map (eA.inv ≫ f) ≫
            (shiftFunctorAdd' _ 11 (-n) (11 - n) (by omega)).inv.app A_obj
          have hf' : f' = 0 := @Subsingleton.elim _ hSub f' 0
          have h1 : (shiftFunctor _ (-n)).map (eA.inv ≫ f) ≫
              (shiftFunctorAdd' _ 11 (-n) (11 - n) (by omega)).inv.app A_obj = 0 :=
            (cancel_epi ((shiftFunctorCompIsoId _ n (-n) (by omega)).inv.app A_obj)).mp
              (by simpa [f', Category.assoc] using hf')
          have h2 : (shiftFunctor _ (-n)).map (eA.inv ≫ f) = 0 :=
            (cancel_mono ((shiftFunctorAdd' _ 11 (-n) (11 - n) (by omega)).inv.app A_obj)).mp (by simpa using h1)
          have h3 : eA.inv ≫ f = 0 := (shiftFunctor _ (-n)).map_injective (by simpa using h2)
          exact (cancel_epi eA.inv).mp (by simpa using h3)
        exact one_ne_zero (hZA_11.some.symm.injective (@Subsingleton.elim _ hSubZ _ _))
      subst hn; exact ⟨eA⟩
    · exfalso
      rcases hB with ⟨eB⟩
      have hBA : ExtVanish Z A_obj :=
        extVanish_of_iso_left eB.symm (extVanish_shift_left n (hC6'_exc.2 4 5 (by decide)))
      exact one_ne_zero (hZA_11.some.symm.injective (@Subsingleton.elim _ (hBA 11) _ _))
    · exfalso
      rcases hC with ⟨eC⟩
      have hCB : ExtVanish Z B_obj :=
        extVanish_of_iso_left eC.symm (extVanish_shift_left n hC_orth_B)
      exact one_ne_zero (hZB_10.some.symm.injective (@Subsingleton.elim _ (hCB 10) _ _))
  -- Step 4: Deduce `τ_ℛ^6 F ≅ E[11]`, `τ_ℛ^6 E ≅ F[11]`, `τ_ℛ^{12} E ≅ E[22]`, `τ_ℛ^{12} F ≅ F[22]`!
  rcases hZ_iso_A with ⟨eZA⟩
  have hTau6F : Nonempty ((functorPow tauR.functor 6).obj FR ≅ ER⟦(11 : ℤ)⟧) :=
    ⟨tauR.functor.mapIso eZA ≪≫ (tauR.functor.commShiftIso 11).app A_obj ≪≫
      (shiftFunctor _ (11 : ℤ)).mapIso (hTauA_iso_B ≪≫ hB_iso_E)⟩
  rcases hTau6F with ⟨e6F⟩
  have hTau6E : Nonempty ((functorPow tauR.functor 6).obj ER ≅ FR⟦(11 : ℤ)⟧) := by
    rcases sigmaR_swap_ER_FR D hCore T sigmaStar sigmaR P hGeom hSigmaR hE hF with ⟨⟨eSigE⟩, ⟨eSigF⟩⟩
    rcases sigmaR_comm_tauR_pow_obj D hCore T sigmaStar hB0 tauR sigmaR P hGeom hTauR hSigmaR 6 FR with ⟨eComm6⟩
    have e1 : (functorPow tauR.functor 6).obj ER ≅ sigmaR.functor.obj ((functorPow tauR.functor 6).obj FR) :=
      (functorPow tauR.functor 6).mapIso eSigF.symm ≪≫ eComm6.symm
    have e2 : sigmaR.functor.obj ((functorPow tauR.functor 6).obj FR) ≅ FR⟦(11 : ℤ)⟧ :=
      sigmaR.functor.mapIso e6F ≪≫ (sigmaR.functor.commShiftIso 11).app ER ≪≫
        (shiftFunctor _ (11 : ℤ)).mapIso eSigE
    exact ⟨e1 ≪≫ e2⟩
  rcases hTau6E with ⟨e6E⟩
  have hTau12E : Nonempty ((functorPow tauR.functor 12).obj ER ≅ ER⟦(22 : ℤ)⟧) := by
    letI := functorPow_commShift tauR.functor 6
    have e1 : (functorPow tauR.functor 12).obj ER ≅ (functorPow tauR.functor 6).obj ((functorPow tauR.functor 6).obj ER) :=
      (functorPow_add_iso tauR.functor 6 6).app ER
    have e2 : (functorPow tauR.functor 6).obj ((functorPow tauR.functor 6).obj ER) ≅ ER⟦(22 : ℤ)⟧ :=
      (functorPow tauR.functor 6).mapIso e6E ≪≫
        ((functorPow tauR.functor 6).commShiftIso 11).app FR ≪≫
        (shiftFunctor _ (11 : ℤ)).mapIso e6F ≪≫
        (shiftFunctorAdd' _ 11 11 22 rfl).symm.app ER
    exact ⟨e1 ≪≫ e2⟩
  have hTau12F : Nonempty ((functorPow tauR.functor 12).obj FR ≅ FR⟦(22 : ℤ)⟧) := by
    letI := functorPow_commShift tauR.functor 6
    have e1 : (functorPow tauR.functor 12).obj FR ≅ (functorPow tauR.functor 6).obj ((functorPow tauR.functor 6).obj FR) :=
      (functorPow_add_iso tauR.functor 6 6).app FR
    have e2 : (functorPow tauR.functor 6).obj ((functorPow tauR.functor 6).obj FR) ≅ FR⟦(22 : ℤ)⟧ :=
      (functorPow tauR.functor 6).mapIso e6F ≪≫
        ((functorPow tauR.functor 6).commShiftIso 11).app ER ≪≫
        (shiftFunctor _ (11 : ℤ)).mapIso e6E ≪≫
        (shiftFunctorAdd' _ 11 11 22 rfl).symm.app FR
    exact ⟨e1 ≪≫ e2⟩
  -- Step 5: Objectwise Serre functor `𝕊_ℛ(τ_ℛ^m E) ≅ (τ_ℛ^{m+1} E)[-1]` and `𝕊_ℛ(τ_ℛ^m F) ≅ (τ_ℛ^{m+1} F)[-1]`!
  -- From Lemma 5.2(2): `serreR⁻¹(τ^{m+1} X [-1]) ≅ τ^{11}(τ^{m+1} X [-1])[-21] ≅ τ^{12}(τ^m X)[-22] ≅ τ^m X`!
  have hSerreStep : ∀ (X : R.FullSubcategory)
      (hX12 : (functorPow tauR.functor 12).obj X ≅ X⟦(22 : ℤ)⟧) (m : ℕ),
      Nonempty (serreR.equiv.functor.obj ((functorPow tauR.functor m).obj X) ≅
        ((functorPow tauR.functor (m + 1)).obj X)⟦(-1 : ℤ)⟧) := by
    intro X hX12 m
    letI := functorPow_commShift tauR.functor 11
    letI := functorPow_commShift tauR.functor m
    rcases lemma_5_2_serre_inv_obj D hCore T sigmaStar hN hB0 tauR serreR P P12.octahedral_X hTauR
      (((functorPow tauR.functor (m + 1)).obj X)⟦(-1 : ℤ)⟧) with ⟨eInv⟩
    -- `serreR⁻¹((τ^{m+1} X)[-1]) ≅ (τ^{11}((τ^{m+1} X)[-1]))[-21] ≅ (τ^m(τ^{12} X))[-22] ≅ τ^m X`!
    have eComm12 : (functorPow tauR.functor 11).obj ((functorPow tauR.functor (m + 1)).obj X) ≅
        (functorPow tauR.functor m).obj ((functorPow tauR.functor 12).obj X) := by
      have eA : (functorPow tauR.functor 11).obj ((functorPow tauR.functor (m + 1)).obj X) ≅
          (functorPow tauR.functor ((m + 1) + 11)).obj X :=
        ((functorPow_add_iso tauR.functor (m + 1) 11).app X).symm
      have eB : (functorPow tauR.functor ((m + 1) + 11)).obj X ≅ (functorPow tauR.functor (12 + m)).obj X :=
        eqToIso (by congr 2; omega)
      have eC : (functorPow tauR.functor (12 + m)).obj X ≅
          (functorPow tauR.functor m).obj ((functorPow tauR.functor 12).obj X) :=
        (functorPow_add_iso tauR.functor 12 m).app X
      exact eA ≪≫ eB ≪≫ eC
    have eBack : serreR.equiv.inverse.obj (((functorPow tauR.functor (m + 1)).obj X)⟦(-1 : ℤ)⟧) ≅
        (functorPow tauR.functor m).obj X :=
      eInv ≪≫
        (shiftFunctor _ (-21 : ℤ)).mapIso (((functorPow tauR.functor 11).commShiftIso (-1 : ℤ)).app _) ≪≫
        (shiftFunctorAdd' _ (-1) (-21) (-22) (by omega)).symm.app _ ≪≫
        (shiftFunctor _ (-22 : ℤ)).mapIso (eComm12 ≪≫ (functorPow tauR.functor m).mapIso hX12 ≪≫
          ((functorPow tauR.functor m).commShiftIso 22).app X) ≪≫
        (shiftFunctorCompIsoId _ 22 (-22) (by omega)).app ((functorPow tauR.functor m).obj X)
    exact ⟨serreR.equiv.functor.mapIso eBack.symm ≪≫ serreR.equiv.counitIso.app _⟩
  exact ⟨⟨e6F⟩, ⟨e6E⟩, hTau12E, hTau12F,
    fun m => hSerreStep ER hTau12E.some m,
    fun m => hSerreStep FR hTau12F.some m⟩

end Periodicity

end E6Adjoint.Proofs.Section5
