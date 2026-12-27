-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Geometry.E6AdjointPinning
public import E6Adjoint.Foundations.TrivialLine
public import E6Adjoint.Foundations.BundleExtension
public import E6Adjoint.Derived.ContactTriangles
public import E6Adjoint.Derived.ContactRigidity
public import E6Adjoint.Combinatorics.Proofs.Section3Helpers
public import E6Adjoint.Combinatorics.Proofs.Section3Extra

@[expose] public section

/-!
# Section 3 of the paper: Exceptionality, Diagram Invariance, and Prefix-Truncated Lefschetz Structure

Conditional deductions in `BoundedCoherentDerived D.X.X` from the stated geometric and categorical inputs.
- **Lemma 3.1** (`lemma_3_1_vanish`): all irreducible-to-irreducible `Ext^•` vanishings.
- **Lemma 3.2** (`lemma_3_2_Ttilde_O`, `lemma_3_2_O_Ttilde`, `lemma_3_2_Ttilde_Ttilde`,
  `lemma_3_2_Ttilde_exceptional`): self-exceptionality and twists of `T̃_X` via contact filtration,
  non-split connecting iso, Serre duality, and the `M₂` monad (`extIsoShiftOfDistTriangleMidZero`).
- **Lemma 3.3** (`lemma_3_3_Ttilde_S1`, `lemma_3_3_Ttilde_S6`, `lemma_3_3_S1_Ttilde`,
  `lemma_3_3_S6_Ttilde`): vanishing against `T̃_X` including all three critical twists
  `t = 1 - k` (`k = 1, 2, 3`) via the two triangles of the M₂ monad, plus the `Lmin`
  boundary twists `d ∈ {11, 12}` via `bbw_fromGrT_S1_extra`.
- **Proposition 3.4 & Theorem 1.1(1)**:
  - `theorem_1_1_part1` (`σ^*`-invariance of `ℬ₀` & `𝒩`, rectangular Lefschetz, `66`-object exceptionality),
  - `C1_exceptional_and_pure` (`72`-object exceptionality + `IsPureVectorBundle` & rank `≤ 56`),
  - `Lmin_and_mutated_exceptional` (`IsLefschetzDecomposition T Lmin_dec`, `M₇ ≅ 𝒮^{3ω₆}`,
    and `IsPrefixTruncatedLefschetzCollection k T A_mut supp`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Pretriangulated
open E6Adjoint.Triangulated E6Adjoint.TriangulatedCalculus E6Adjoint.Bundles
open E6Adjoint.GroupScheme E6Adjoint.Geometry E6Adjoint.MainStatements
open E6Adjoint.Combinatorics E6Adjoint.Pinning

namespace E6Adjoint.Proofs.Section3

universe u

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
variable [sigmaStar.functor.Additive] [sigmaStar.functor.CommShift ℤ] [sigmaStar.functor.IsTriangulated]
variable [sigmaStar.inverse.Additive] [sigmaStar.inverse.CommShift ℤ] [sigmaStar.inverse.IsTriangulated]

abbrev dom0 (t : ℤ) : IsLP2Dominant (Combinatorics.mk 0 t 0 0 0 0) :=
  isLP2Dominant_mk 0 t 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)

abbrev domW4 (t : ℤ) : IsLP2Dominant (Combinatorics.mk 0 t 0 1 0 0) :=
  isLP2Dominant_mk 0 t 0 1 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)

abbrev domS16 (t : ℤ) : IsLP2Dominant (Combinatorics.mk 1 t 0 0 0 1) :=
  isLP2Dominant_mk 1 t 0 0 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Resolve the `HasZeroMorphisms` diamond between `Preadditive` and `FullSubcategory`. -/
private lemma zero_eq_zero_hom {X Y : BoundedCoherentDerived D.X.X}
    {z1 z2 : HasZeroMorphisms (BoundedCoherentDerived D.X.X)} :
    @OfNat.ofNat (X ⟶ Y) 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ z1 X Y)) =
    @OfNat.ofNat (X ⟶ Y) 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ z2 X Y)) := by
  cases Subsingleton.elim z1 z2; rfl

private lemma preadd_zero_eq_hom_zero {X Y : BoundedCoherentDerived D.X.X}
    {z : HasZeroMorphisms (BoundedCoherentDerived D.X.X)} :
    @OfNat.ofNat (X ⟶ Y) 0
      (@Zero.toOfNat0 _ (@Preadditive.homGroup (BoundedCoherentDerived D.X.X) _ _ X Y).toZero) =
    @OfNat.ofNat (X ⟶ Y) 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ z X Y)) := by
  cases Subsingleton.elim (@Preadditive.preadditiveHasZeroMorphisms (BoundedCoherentDerived D.X.X) _ _) z; rfl

/-! ### 1. Twist-Equivalence Cancellation & Named-to-Irreducible Bridge -/

lemma extVanish_twistByInt (s : ℤ) {X Y : BoundedCoherentDerived D.X.X}
    (h : ExtVanish X Y) :
    ExtVanish (twistByInt D T s X) (twistByInt D T s Y) := by
  have hIterFwd : ∀ (n : ℕ), ExtVanish (Nat.iterate T.functor.obj n X) (Nat.iterate T.functor.obj n Y) := by
    intro n; induction n with
    | zero => exact h
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact extVanish_of_equiv T ih
  have hIterInv : ∀ (n : ℕ), ExtVanish (Nat.iterate T.inverse.obj n X) (Nat.iterate T.inverse.obj n Y) := by
    intro n; induction n with
    | zero => exact h
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact extVanish_of_equiv T.symm ih
  by_cases hs : 0 ≤ s
  · simpa [twistByInt, hs] using hIterFwd s.toNat
  · simpa [twistByInt, hs] using hIterInv (-s).toNat

lemma extVanish_twist_diff {X Y : BoundedCoherentDerived D.X.X} (t₁ t₂ : ℤ)
    (h : ExtVanish (twistByInt D T (t₁ - t₂) X) Y) :
    ExtVanish (twistByInt D T t₁ X) (twistByInt D T t₂ Y) := by
  have h1 := extVanish_twistByInt D T t₂ h
  have eL : twistByInt D T t₂ (twistByInt D T (t₁ - t₂) X) ≅ twistByInt D T t₁ X := by
    have heq : t₂ + (t₁ - t₂) = t₁ := by omega
    exact (twistByInt_add_iso D T t₂ (t₁ - t₂) X) ≪≫ eqToIso (by rw [heq])
  exact extVanish_of_iso_left eL h1

lemma isExceptional_of_iso {X Y : BoundedCoherentDerived D.X.X} (e : X ≅ Y)
    (hX : IsExceptional k X) : IsExceptional k Y := by
  refine ⟨?_, fun n hn => ?_⟩
  · rcases hX.1 with ⟨φ⟩
    let conj : (Y ⟶ Y) ≃ₗ[k] (X ⟶ X) :=
      { toFun := fun f => e.hom ≫ f ≫ e.inv
        invFun := fun g => e.inv ≫ g ≫ e.hom
        left_inv := fun f => by simp [Category.assoc]
        right_inv := fun g => by simp [Category.assoc]
        map_add' := fun f g => by simp [Preadditive.comp_add, Preadditive.add_comp]
        map_smul' := fun c f => by simp [Linear.smul_comp, Linear.comp_smul] }
    exact ⟨conj.trans φ⟩
  · have hSub := hX.2 n hn
    refine subsingleton_of_forall_eq 0 fun f => ?_
    have h0 : e.hom ≫ f ≫ (shiftFunctor _ n).map e.inv = 0 := @Subsingleton.elim _ hSub _ 0
    have h1 : f ≫ (shiftFunctor _ n).map e.inv = 0 := (cancel_epi e.hom).mp (by simpa using h0)
    have h2 : (f ≫ (shiftFunctor _ n).map e.inv) ≫ (shiftFunctor _ n).map e.hom = 0 := by
      rw [h1, zero_comp]
    simpa [Category.assoc, ← Functor.map_comp] using h2

lemma isExceptional_of_equiv (Φ : BoundedCoherentDerived D.X.X ≌ BoundedCoherentDerived D.X.X)
    [Φ.functor.Additive] [Φ.functor.Linear k] [Φ.functor.CommShift ℤ]
    {X : BoundedCoherentDerived D.X.X} (hX : IsExceptional k X) :
    IsExceptional k (Φ.functor.obj X) := by
  refine ⟨?_, fun n hn => ?_⟩
  · rcases hX.1 with ⟨φ⟩
    let eEnd : (Φ.functor.obj X ⟶ Φ.functor.obj X) ≃ₗ[k] (X ⟶ X) :=
      { toFun := Φ.functor.preimage
        invFun := Φ.functor.map
        left_inv := Φ.functor.map_preimage
        right_inv := Φ.functor.preimage_map
        map_add' := fun f g => Φ.functor.map_injective (by simp)
        map_smul' := fun c f => Φ.functor.map_injective (by simp) }
    exact ⟨eEnd.trans φ⟩
  · have hSub := hX.2 n hn
    refine subsingleton_of_forall_eq 0 fun f => ?_
    let f' : Φ.functor.obj X ⟶ Φ.functor.obj (X⟦n⟧) :=
      f ≫ ((Φ.functor.commShiftIso n).app X).inv
    have h0 : Φ.functor.preimage f' = 0 := @Subsingleton.elim _ hSub _ 0
    have hf' : f' = 0 := by
      have := congrArg Φ.functor.map h0
      simpa [Functor.map_preimage] using this
    exact (cancel_mono (((Φ.functor.commShiftIso n).app X).inv)).mp (by simpa [f'] using hf')

lemma isExceptional_twistByInt [T.functor.Linear k] [T.inverse.Linear k]
    (t : ℤ) {X : BoundedCoherentDerived D.X.X} (hX : IsExceptional k X) :
    IsExceptional k (twistByInt D T t X) := by
  have hF : ∀ n : ℕ, IsExceptional k (Nat.iterate T.functor.obj n X) := by
    intro n; induction n with
    | zero => exact hX
    | succ n ih => rw [Function.iterate_succ_apply']; exact isExceptional_of_equiv D T ih
  have hI : ∀ n : ℕ, IsExceptional k (Nat.iterate T.inverse.obj n X) := by
    intro n; induction n with
    | zero => exact hX
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have : T.symm.functor.Linear k := inferInstanceAs (T.inverse.Linear k)
      exact isExceptional_of_equiv D T.symm ih
  by_cases ht : 0 ≤ t
  · simpa [twistByInt, ht] using hF t.toNat
  · simpa [twistByInt, ht] using hI (-t).toNat

def namedObj_twist_iso (P : PrintedInputsThm11 D hCore T sigmaStar) (kind : Kind) (s t : ℤ) :
    twistByInt D T s (namedObj D hCore P.cohAll T (kind, t)) ≅
      namedObj D hCore P.cohAll T (kind, s + t) := by
  cases kind <;> exact twistByInt_add_iso D T s t _

/-- The trivial representation gives the structure sheaf by gluing.
This also fixes the degree-zero derived object. -/
theorem structure_sheaf_zero_weight (P : PrintedInputsThm11 D hCore T sigmaStar) :
    Nonempty (pureCohObj (structureSheaf D.X.X) hCore.cohO ≅
      irredObj D P.cohAll (Combinatorics.mk 0 0 0 0 0 0) (dom0 0)) := by
  let := schemeHasDerivedCategory D.X.X
  have e : D.S_bundle (Combinatorics.mk 0 0 0 0 0 0) (dom0 0) ≅ structureSheaf D.X.X :=
    homogeneousVectorBundleIsoStructureSheaf D.X
      (D.irredP2Rep (Combinatorics.mk 0 0 0 0 0 0) (dom0 0)) P.zero_weight_trivial
  exact ⟨(isBoundedCoherent D.X.X).ι.preimageIso
    ((DerivedCategory.singleFunctor D.X.X.Modules 0).mapIso e.symm)⟩

lemma namedObj_iso_irredObj (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    (X_obj : Obj) (w : Wt) (hw : objWt X_obj = some w) (hDom : IsLP2Dominant w) :
    Nonempty (namedObj D hCore P.cohAll T X_obj ≅ irredObj D P.cohAll w hDom) := by
  rcases X_obj with ⟨kind, t⟩
  cases kind with
  | T => simp [objWt] at hw
  | O =>
    simp only [objWt, Option.some.injEq] at hw
    subst hw
    rcases structure_sheaf_zero_weight D hCore T sigmaStar P with ⟨e0⟩
    rcases hGeom.1 (Combinatorics.mk 0 0 0 0 0 0) (dom0 0) t (P.cohAll _ _) (P.cohAll _ _) with ⟨et⟩
    have htwist : ∀ (s : ℤ) {A B : BoundedCoherentDerived D.X.X}, (A ≅ B) →
        (twistByInt D T s A ≅ twistByInt D T s B) := by
      intro s A B e
      by_cases hs : 0 ≤ s
      · simp only [twistByInt, hs, ↓reduceIte]; exact iterMapIso T.functor s.toNat e
      · simp only [twistByInt, hs, ↓reduceIte]; exact iterMapIso T.inverse (-s).toNat e
    have heq : (Combinatorics.mk 0 0 0 0 0 0) + t • fundWeight 1 = Combinatorics.mk 0 t 0 0 0 0 := by
      funext j; fin_cases j <;> simp [Combinatorics.mk, fundWeight, Pi.single_apply]
    refine ⟨htwist t e0 ≪≫ et ≪≫ eqToIso ?_⟩
    exact pureCohObj_eq_of_eq (by
      show D.S_bundle ((Combinatorics.mk 0 0 0 0 0 0) + t • fundWeight 1) _ =
        D.S_bundle (Combinatorics.mk 0 t 0 0 0 0) _
      congr 1) _ _
  | S1 a =>
    simp only [objWt, Option.some.injEq] at hw
    subst hw
    rcases hGeom.1 (a • fundWeight 0) (isLP2Dominant_nsmul_omega1 a) t (P.cohAll _ _) (P.cohAll _ _) with ⟨et⟩
    have heq : (a • fundWeight 0) + t • fundWeight 1 = Combinatorics.mk (a : ℤ) t 0 0 0 0 :=
      (mk_a_t_w1_eq a t).symm
    refine ⟨et ≪≫ eqToIso ?_⟩
    exact pureCohObj_eq_of_eq (by
      show D.S_bundle ((a • fundWeight 0) + t • fundWeight 1) _ =
        D.S_bundle (Combinatorics.mk (a : ℤ) t 0 0 0 0) _
      congr 1) _ _
  | S6 a =>
    simp only [objWt, Option.some.injEq] at hw
    subst hw
    rcases hGeom.1 (a • fundWeight 5) (isLP2Dominant_nsmul_omega6 a) t (P.cohAll _ _) (P.cohAll _ _) with ⟨et⟩
    have heq : (a • fundWeight 5) + t • fundWeight 1 = Combinatorics.mk 0 t 0 0 0 (a : ℤ) :=
      (mk_a_t_w6_eq a t).symm
    refine ⟨et ≪≫ eqToIso ?_⟩
    exact pureCohObj_eq_of_eq (by
      show D.S_bundle ((a • fundWeight 5) + t • fundWeight 1) _ =
        D.S_bundle (Combinatorics.mk 0 t 0 0 0 (a : ℤ)) _
      congr 1) _ _

/-! ### 2. Contact 3-Step Filtration of `T̃_X(t)` & Lemma 3.1 -/

/-- Extend a short exact sequence on X in the bounded coherent category,
using the actual two maps of sheaves. Full faithfulness of the derived
single functor detects splitting. -/
theorem coherent_extension (P : PrintedInputsThm11 D hCore T sigmaStar)
    {ns : Prop} {A B Z : D.X.X.Modules} (hA : IsCoherent A) (hB : IsCoherent B)
    (hZ : IsCoherent Z) (i : A ⟶ B) (p : B ⟶ Z)
    (hz : i ≫ p = 0) (hs : (ShortComplex.mk i p hz).ShortExact)
    (hn : ns → ¬ ∃ s, s ≫ p = 𝟙 Z) :
    Contact.Extension ns (pureCohObj A hA) (pureCohObj B hB) (pureCohObj Z hZ) := by
  let := schemeHasDerivedCategory D.X.X
  obtain ⟨ha, hc, ht⟩ := P.exact_inclusion
  exact Contact.Extension.lift (isBoundedCoherent D.X.X).ι
    (Contact.Extension.of_shortExact hs hn)

private theorem twist_extension {ns : Prop} {A B Z : BoundedCoherentDerived D.X.X}
    (h : Contact.Extension ns A B Z) (t : ℤ) :
    Contact.Extension ns (twistByInt D T t A) (twistByInt D T t B) (twistByInt D T t Z) := by
  by_cases ht : 0 ≤ t
  · simpa only [twistByInt, ht, ↓reduceIte] using h.iterate T.functor t.toNat
  · simpa only [twistByInt, ht, ↓reduceIte] using h.iterate T.inverse (-t).toNat

/-- The two contact triangles of §2.1 at any integral twist. -/
theorem contact_triangles (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar) (t : ℤ) :
    ∃ (TX_t : BoundedCoherentDerived D.X.X)
      (triExt triTan : Triangle (BoundedCoherentDerived D.X.X)),
      triExt ∈ distTriang _ ∧
      triExt.obj₁ = namedObj D hCore P.cohAll T (.O, t) ∧
      triExt.obj₂ = namedObj D hCore P.cohAll T (.T, t) ∧
      triExt.obj₃ = TX_t ∧
      triTan ∈ distTriang _ ∧
      triTan.obj₁ = irredObj D P.cohAll (Combinatorics.mk 0 (t - 1) 0 1 0 0) (domW4 (t - 1)) ∧
      triTan.obj₂ = TX_t ∧
      triTan.obj₃ = namedObj D hCore P.cohAll T (.O, t + 1) ∧
      triExt.mor₃ ≠ 0 := by
  obtain ⟨hTX, i, p, hz, hs⟩ := P.contact_sequence
  obtain ⟨ι, π, hz', hs', hn⟩ := hCore.contactExt
  have hE := coherent_extension D hCore T sigmaStar P (ns := True) hCore.cohO
    hCore.cohTtilde hTX ι π hz' hs' (fun _ => hn)
  have hF := coherent_extension D hCore T sigmaStar P (ns := False)
    (P.cohAll _ (domW4 (-1))) hTX (P.cohAll _ (dom0 1)) i p hz hs False.elim
  obtain ⟨f, g, δ, h1, hδ⟩ := twist_extension D T hE t
  obtain ⟨e4⟩ := hGeom.1 _ (domW4 (-1)) t (P.cohAll _ _) (P.cohAll _ _)
  have e4' : twistByInt D T t (irredObj D P.cohAll (Combinatorics.mk 0 (-1) 0 1 0 0) (domW4 (-1))) ≅
      irredObj D P.cohAll (Combinatorics.mk 0 (t - 1) 0 1 0 0) (domW4 (t - 1)) := by
    have eq4 : Combinatorics.mk 0 (-1) 0 1 0 0 + t • fundWeight 1 =
        Combinatorics.mk 0 (t - 1) 0 1 0 0 := by
      funext j; fin_cases j <;> simp [Combinatorics.mk, fundWeight, Pi.single_apply] <;> ring
    refine e4 ≪≫ eqToIso (pureCohObj_eq_of_eq ?_ _ _)
    unfold E6AdjointObjects.S_bundleTwist
    congr 1
  obtain ⟨e1⟩ := namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.O, 1)
    (Combinatorics.mk 0 1 0 0 0 0) rfl (dom0 1)
  have et : twistByInt D T t (irredObj D P.cohAll (Combinatorics.mk 0 1 0 0 0 0) (dom0 1)) ≅
      namedObj D hCore P.cohAll T (.O, t + 1) := by
    have lift : twistByInt D T t (irredObj D P.cohAll (Combinatorics.mk 0 1 0 0 0 0) (dom0 1)) ≅
        twistByInt D T t (namedObj D hCore P.cohAll T (.O, 1)) := by
      by_cases ht : 0 ≤ t
      · simpa only [twistByInt, ht, ↓reduceIte] using iterMapIso T.functor t.toNat e1.symm
      · simpa only [twistByInt, ht, ↓reduceIte] using iterMapIso T.inverse (-t).toNat e1.symm
    exact lift ≪≫ namedObj_twist_iso D hCore T sigmaStar P .O t 1
  obtain ⟨i', p', d', h2, _⟩ := (twist_extension D T hF t).transport e4' (Iso.refl _) et
  refine ⟨_, Triangle.mk f g δ, Triangle.mk i' p' d', h1, rfl, rfl, rfl, h2, rfl, rfl, rfl, ?_⟩
  exact fun he => hδ trivial (he.trans (zero_eq_zero_hom D))

/-- The two contact sequences have successive ranks 20, 1 and 1.
The degree-zero claim and the rank follow together by extension closure
in the ambient derived category. -/
theorem contact_purity (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar) (t : ℤ) :
    letI := schemeHasDerivedCategory D.X.X
    IsPureVectorBundleOfRank D.X.X (namedObj D hCore P.cohAll T (.T, t)).obj 22 := by
  let := schemeHasDerivedCategory D.X.X
  obtain ⟨ha, hc, ht⟩ := P.exact_inclusion
  obtain ⟨TX, e, d, he, he1, he2, he3, hd, hd1, hd2, hd3, _⟩ :=
    contact_triangles D hCore T sigmaStar P hGeom t
  have hLine (r : ℤ) :
      IsPureVectorBundleOfRank D.X.X (namedObj D hCore P.cohAll T (.O, r)).obj 1 := by
    obtain ⟨l⟩ := namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.O, r) _ rfl (dom0 r)
    have h := isPureVectorBundle_and_rank_of_iso_pureCohObj l (D.S_bundle_locallyFree _ _)
    have hr : lp2Rank (Combinatorics.mk 0 r 0 0 0 0) = 1 := by
      change a5WeylDim 0 0 0 0 0 = 1; decide
    exact ⟨h.1.1, by rw [← hr]; exact h.2⟩
  have hPiece : IsPureVectorBundleOfRank D.X.X d.obj₁.obj 20 := by
    rw [hd1]
    have h := isPureVectorBundle_pureCohObj_of_locallyFree _
      (P.cohAll _ (domW4 (t - 1))) (D.S_bundle_locallyFree _ _)
    have hr : lp2Rank (Combinatorics.mk 0 (t - 1) 0 1 0 0) = 20 := by
      change a5WeylDim 0 0 1 0 0 = 20; decide
    exact ⟨h.1.1, by rw [← hr]; exact h.2⟩
  let F := (isBoundedCoherent D.X.X).ι
  have hrTX : IsPureVectorBundleOfRank D.X.X d.obj₂.obj 21 :=
    isPureVectorBundleOfRank_of_distTriang _ (F.map_distinguished _ hd) hPiece
      (show IsPureVectorBundleOfRank D.X.X d.obj₃.obj 1 by rw [hd3]; exact hLine _)
  have hrE : IsPureVectorBundleOfRank D.X.X e.obj₂.obj 22 :=
    isPureVectorBundleOfRank_of_distTriang _ (F.map_distinguished _ he)
      (show IsPureVectorBundleOfRank D.X.X e.obj₁.obj 1 by rw [he1]; exact hLine _)
      (show IsPureVectorBundleOfRank D.X.X e.obj₃.obj 21 by rw [he3, ← hd2]; exact hrTX)
  rwa [he2] at hrE

/-- Twists preserve a filtration with constant graded object, with the same multiplicity. -/
private theorem twist_replicate {X L : BoundedCoherentDerived D.X.X} {n : ℕ}
    (h : HasFiniteFiltration X (List.replicate n L)) (t : ℤ) :
    HasFiniteFiltration (twistByInt D T t X) (List.replicate n (twistByInt D T t L)) := by
  have hIter (F : BoundedCoherentDerived D.X.X ⥤ BoundedCoherentDerived D.X.X)
      [F.Additive] [F.CommShift ℤ] [F.IsTriangulated] (m : ℕ) :
      HasFiniteFiltration (F.obj^[m] X) (List.replicate n (F.obj^[m] L)) := by
    induction m with
    | zero => exact h
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simpa only [List.map_replicate] using ih.mapExact F
  by_cases ht : 0 ≤ t
  · simpa only [twistByInt, ht, ↓reduceIte] using hIter T.functor t.toNat
  · simpa only [twistByInt, ht, ↓reduceIte] using hIter T.inverse (-t).toNat

set_option maxHeartbeats 650000 in
/-- Proposition 2.1. Balance the dual map in the equivariant line, split the
monad into short exact sequences, and pass to both triangles at twist t. -/
theorem monad_M2_triangles (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar) (t : ℤ) :
    ∃ (Z2_t Mid_t : BoundedCoherentDerived D.X.X)
      (tri1 tri2 : Triangle (BoundedCoherentDerived D.X.X)),
      tri1 ∈ distTriang _ ∧
      tri1.obj₁ = Z2_t ∧ tri1.obj₂ = Mid_t ∧ tri1.obj₃ = namedObj D hCore P.cohAll T (.T, t) ∧
      HasFiniteFiltration Mid_t (List.replicate 79 (namedObj D hCore P.cohAll T (.O, t))) ∧
      tri2 ∈ distTriang _ ∧
      tri2.obj₁ = namedObj D hCore P.cohAll T (.T, t - 1) ∧
      tri2.obj₂ = Z2_t ∧
      tri2.obj₃ = irredObj D P.cohAll (Combinatorics.mk 1 (t - 1) 0 0 0 1) (domS16 (t - 1)) := by
  let := schemeHasDerivedCategory D.X.X
  obtain ⟨lin, A, U, hA, hW, ⟨eA⟩, ⟨eW⟩, hEval⟩ := P.adjoint_evaluation
  obtain ⟨Z, m, p, i, q, hz1, hz2, hs1, hs2⟩ := AdjointMonad.two_sequences hEval
  have hAZ : IsLocallyFreeOfRank A 22 := by
    let H := DerivedCategory.homologyFunctor D.X.X.Modules 0
    have e := H.mapIso ((isBoundedCoherent D.X.X).ι.mapIso eA.symm)
    exact isLocallyFreeOfRank_of_iso
      (e ≪≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso D.X.X.Modules 0).app A)
      (contact_purity D hCore T sigmaStar P hGeom (-1)).2
  have hZ : IsCoherent Z :=
    isCoherent_of_isLocallyFreeOfRank hCore.cohO
      (isLocallyFreeOfRank_of_shortExact _ hs2 hAZ (D.S_bundle_locallyFree _ (domS16 (-1))))
  have h₁ := coherent_extension D hCore T sigmaStar P (ns := False)
    hZ hW hCore.cohTtilde m p hz1 hs1 False.elim
  have h₂ := coherent_extension D hCore T sigmaStar P (ns := False)
    hA hZ (P.cohAll _ (domS16 (-1))) i q hz2 hs2 False.elim
  have hFil := (E6Adjoint.KoszulTransfer.directSum_filtration
    (List.replicate 79 (pureCohObj (structureSheaf D.X.X) hCore.cohO))).ofIso eW.symm
  obtain ⟨m', p', d₁, ht₁, _⟩ := twist_extension D T h₁ t
  have eL := namedObj_twist_iso D hCore T sigmaStar P .T t (-1)
  rw [show t + (-1) = t - 1 by omega] at eL
  obtain ⟨eH⟩ := hGeom.1 _ (domS16 (-1)) t (P.cohAll _ _) (P.cohAll _ _)
  have eR : twistByInt D T t (irredObj D P.cohAll (Combinatorics.mk 1 (-1) 0 0 0 1) (domS16 (-1))) ≅
      irredObj D P.cohAll (Combinatorics.mk 1 (t-1) 0 0 0 1) (domS16 (t-1)) := by
    have eq : Combinatorics.mk 1 (-1) 0 0 0 1 + t • fundWeight 1 =
        Combinatorics.mk 1 (t - 1) 0 0 0 1 := by
      funext j; fin_cases j <;> simp [Combinatorics.mk, fundWeight, Pi.single_apply] <;> ring
    refine eH ≪≫ eqToIso (pureCohObj_eq_of_eq ?_ _ _)
    unfold E6AdjointObjects.S_bundleTwist
    congr 1
  obtain ⟨i', q', d₂, ht₂, _⟩ :=
    (twist_extension D T (h₂.transport eA (Iso.refl _) (Iso.refl _)) t).transport eL (Iso.refl _) eR
  exact ⟨_, _, Triangle.mk m' p' d₁, Triangle.mk i' q' d₂, ht₁, rfl, rfl, rfl,
    twist_replicate D T hFil t, ht₂, rfl, rfl, rfl⟩

theorem contact_filtration_Ttilde (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar) (t : ℤ) :
    ∃ (TX_t : BoundedCoherentDerived D.X.X),
      HasFiniteFiltration (namedObj D hCore P.cohAll T (.T, t))
        [TX_t, namedObj D hCore P.cohAll T (.O, t)] ∧
      HasFiniteFiltration TX_t
        [namedObj D hCore P.cohAll T (.O, t + 1), irredObj D P.cohAll (Combinatorics.mk 0 (t - 1) 0 1 0 0) (domW4 (t - 1))] := by
  obtain ⟨TX_t, triExt, triTan, hExt, hE1, hE2, hE3, hTan, hT1, hT2, hT3, _⟩ :=
    contact_triangles D hCore T sigmaStar P hGeom t
  refine ⟨TX_t, ?_, ?_⟩
  · exact HasFiniteFiltration.cons triExt hExt hE1 hE2 hE3 (HasFiniteFiltration.singleton _)
  · exact HasFiniteFiltration.cons triTan hTan hT1 hT2 hT3 (HasFiniteFiltration.singleton _)

theorem lemma_3_1_vanish (P : PrintedInputsThm11 D hCore T sigmaStar) (X_obj Y_obj : Obj)
    (h : extIrr X_obj Y_obj = some []) :
    ExtVanish (namedObj D hCore P.cohAll T X_obj) (namedObj D hCore P.cohAll T Y_obj) :=
  P.bbw_irr_ext_vanish X_obj Y_obj h

/-! ### 3. Lemma 3.2: Self-Exceptionality & Twists of `T̃_X` -/

lemma extVanish_Ttilde_irred_of_fromGrT (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    (v : Wt) (hv : IsLP2Dominant v) (d : ℤ)
    (hGr : extProfile (fromGrT v d) = some []) :
    ExtVanish (namedObj D hCore P.cohAll T (.T, d)) (irredObj D P.cohAll v hv) := by
  have hPiece : ∀ (g : Wt) (hg : g ∈ grT) (hgD : IsLP2Dominant (twist d g)),
      ExtVanish (irredObj D P.cohAll (twist d g) hgD) (irredObj D P.cohAll v hv) := by
    intro g hg hgD
    have hsub : extProfile (tensorMinuscule (twist (-d) v) (dualL g)) = some [] :=
      extProfile_fromGrT_mem hGr hg
    exact P.bbw_pair_vanish (twist d g) v hgD hv
      (tensorMinuscule (twist (-d) v) (dualL g))
      (Or.inl (Or.inr ⟨(grT_minuscule hg).2 d, (tensorMinuscule_twist_comm v g d).symm⟩)) hsub
  obtain ⟨TX_d, hF1, hF2⟩ := contact_filtration_Ttilde D hCore T sigmaStar P hGeom d
  have hO0 : ExtVanish (namedObj D hCore P.cohAll T (.O, d)) (irredObj D P.cohAll v hv) := by
    rcases namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.O, d) (Combinatorics.mk 0 d 0 0 0 0) rfl (dom0 d) with ⟨e⟩
    have hEqW : twist d (Combinatorics.mk 0 0 0 0 0 0) = Combinatorics.mk 0 d 0 0 0 0 := by
      funext j; fin_cases j <;> simp [twist, Combinatorics.mk]
    have hV := hPiece (Combinatorics.mk 0 0 0 0 0 0) (by simp [grT]) (by rw [hEqW]; exact dom0 d)
    have eEq : irredObj D P.cohAll (twist d (Combinatorics.mk 0 0 0 0 0 0)) (by rw [hEqW]; exact dom0 d) ≅
        irredObj D P.cohAll (Combinatorics.mk 0 d 0 0 0 0) (dom0 d) :=
      eqToIso (pureCohObj_eq_of_eq (by
        show D.S_bundle (twist d (Combinatorics.mk 0 0 0 0 0 0)) _ = D.S_bundle (Combinatorics.mk 0 d 0 0 0 0) _
        congr 1) _ _)
    exact extVanish_of_iso_left (eEq ≪≫ e.symm) hV
  have hO1 : ExtVanish (namedObj D hCore P.cohAll T (.O, d + 1)) (irredObj D P.cohAll v hv) := by
    rcases namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.O, d + 1) (Combinatorics.mk 0 (d + 1) 0 0 0 0) rfl (dom0 (d + 1)) with ⟨e⟩
    have hEqW : twist d (Combinatorics.mk 0 1 0 0 0 0) = Combinatorics.mk 0 (d + 1) 0 0 0 0 := by
      funext j; fin_cases j <;> simp [twist, Combinatorics.mk] <;> ring
    have hV := hPiece (Combinatorics.mk 0 1 0 0 0 0) (by simp [grT]) (by rw [hEqW]; exact dom0 (d + 1))
    have eEq : irredObj D P.cohAll (twist d (Combinatorics.mk 0 1 0 0 0 0)) (by rw [hEqW]; exact dom0 (d + 1)) ≅
        irredObj D P.cohAll (Combinatorics.mk 0 (d + 1) 0 0 0 0) (dom0 (d + 1)) :=
      eqToIso (pureCohObj_eq_of_eq (by
        show D.S_bundle (twist d (Combinatorics.mk 0 1 0 0 0 0)) _ = D.S_bundle (Combinatorics.mk 0 (d + 1) 0 0 0 0) _
        congr 1) _ _)
    exact extVanish_of_iso_left (eEq ≪≫ e.symm) hV
  have hSw4 : ExtVanish (irredObj D P.cohAll (Combinatorics.mk 0 (d - 1) 0 1 0 0) (domW4 (d - 1))) (irredObj D P.cohAll v hv) := by
    have hEqW : twist d (Combinatorics.mk 0 (-1) 0 1 0 0) = Combinatorics.mk 0 (d - 1) 0 1 0 0 := by
      funext j; fin_cases j <;> simp [twist, Combinatorics.mk] <;> ring
    have hV := hPiece (Combinatorics.mk 0 (-1) 0 1 0 0) (by simp [grT]) (by rw [hEqW]; exact domW4 (d - 1))
    exact extVanish_of_iso_left (eqToIso (pureCohObj_eq_of_eq (by
      show D.S_bundle (twist d (Combinatorics.mk 0 (-1) 0 1 0 0)) _ = D.S_bundle (Combinatorics.mk 0 (d - 1) 0 1 0 0) _
      congr 1) _ _)) hV
  have hTX : ExtVanish TX_d (irredObj D P.cohAll v hv) :=
    extVanish_left_of_hasFiniteFiltration hF2 (by intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl <;> assumption)
  exact extVanish_left_of_hasFiniteFiltration hF1 (by intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl <;> assumption)

lemma extVanish_irred_Ttilde_of_toGrT (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    (v : Wt) (_hv : IsLP2Dominant v) (d : ℤ) (hvd : IsLP2Dominant (twist d v))
    (hGr : extProfile (toGrT v d) = some []) :
    ExtVanish (irredObj D P.cohAll (twist d v) hvd) (namedObj D hCore P.cohAll T (.T, 0)) := by
  have hPiece : ∀ (g : Wt) (hg : g ∈ grT) (hgD : IsLP2Dominant g),
      ExtVanish (irredObj D P.cohAll (twist d v) hvd) (irredObj D P.cohAll g hgD) := by
    intro g hg hgD
    have hsub : extProfile (tensorMinuscule (twist (-d) (dualL v)) g) = some [] :=
      extProfile_sublist_nil (fun w hw => List.mem_flatMap.mpr ⟨g, hg, hw⟩) hGr
    exact P.bbw_pair_vanish (twist d v) g hvd hgD
      (tensorMinuscule (twist (-d) (dualL v)) g)
      (Or.inl (Or.inl ⟨(grT_minuscule hg).1, by rw [dualL_twist]⟩)) hsub
  obtain ⟨TX_0, hF1, hF2⟩ := contact_filtration_Ttilde D hCore T sigmaStar P hGeom 0
  have hO0 : ExtVanish (irredObj D P.cohAll (twist d v) hvd) (namedObj D hCore P.cohAll T (.O, 0)) := by
    rcases namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.O, 0) (Combinatorics.mk 0 0 0 0 0 0) rfl (dom0 0) with ⟨e⟩
    exact extVanish_of_iso_right e.symm (hPiece (Combinatorics.mk 0 0 0 0 0 0) (by simp [grT]) (dom0 0))
  have hO1 : ExtVanish (irredObj D P.cohAll (twist d v) hvd) (namedObj D hCore P.cohAll T (.O, 1)) := by
    rcases namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.O, 1) (Combinatorics.mk 0 1 0 0 0 0) rfl (dom0 1) with ⟨e⟩
    exact extVanish_of_iso_right e.symm (hPiece (Combinatorics.mk 0 1 0 0 0 0) (by simp [grT]) (dom0 1))
  have hSw4 : ExtVanish (irredObj D P.cohAll (twist d v) hvd)
      (irredObj D P.cohAll (Combinatorics.mk 0 (0 - 1) 0 1 0 0) (domW4 (0 - 1))) :=
    hPiece (Combinatorics.mk 0 (-1) 0 1 0 0) (by simp [grT]) (domW4 (-1))
  have hTX : ExtVanish (irredObj D P.cohAll (twist d v) hvd) TX_0 :=
    extVanish_right_of_hasFiniteFiltration hF2 (by intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl <;> assumption)
  exact extVanish_right_of_hasFiniteFiltration hF1 (by intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl <;> assumption)

set_option maxHeartbeats 450000 in
private theorem lemma_3_2_Ttilde_O_zero (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar) :
    ExtVanish (namedObj D hCore P.cohAll T (.T, 0)) (namedObj D hCore P.cohAll T (.O, 0)) := by
  obtain ⟨TX_0, triExt, triTan, hExt, hE1, hE2, hE3, hTan, hT1, hT2, hT3, hConn⟩ :=
    contact_triangles D hCore T sigmaStar P hGeom 0
  have hO_exc : IsExceptional k (namedObj D hCore P.cohAll T (.O, 0)) :=
    P.bbw_irr_exceptional (.O, 0) (Or.inl rfl)
  have hC : ∀ p : ℤ, p ≠ 1 → Subsingleton (triExt.obj₃ ⟶ (namedObj D hCore P.cohAll T (.O, 0))⟦p⟧) := by
    rw [hE3]
    intro p hp
    have hO1O : ExtVanish (namedObj D hCore P.cohAll T (.O, 1)) (namedObj D hCore P.cohAll T (.O, 0)) :=
      P.bbw_irr_ext_vanish (.O, 1) (.O, 0) bbw_O1_O0
    have hSw4O : ∀ q : ℤ, q ≠ 1 → Subsingleton
        (irredObj D P.cohAll (Combinatorics.mk 0 (0 - 1) 0 1 0 0) (domW4 (0 - 1)) ⟶
          (namedObj D hCore P.cohAll T (.O, 0))⟦q⟧) := by
      intro q hq
      rcases namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.O, 0) (Combinatorics.mk 0 0 0 0 0 0) rfl (dom0 0) with ⟨eO⟩
      have hSub := (P.bbw_single_trivial_ext (Combinatorics.mk 0 (0 - 1) 0 1 0 0) (Combinatorics.mk 0 0 0 0 0 0)
        (domW4 (0 - 1)) (dom0 0) (tensorMinuscule (dualL (Combinatorics.mk 0 (0 - 1) 0 1 0 0)) (Combinatorics.mk 0 0 0 0 0 0))
        1 (Or.inl ⟨by unfold LeviMinuscule; decide, rfl⟩) bbw_Sw4_O0).2 q hq
      refine subsingleton_of_forall_eq 0 fun f => ?_
      have h0 : f ≫ (shiftFunctor _ q).map eO.hom = 0 := @Subsingleton.elim _ hSub _ 0
      exact (cancel_mono ((shiftFunctor _ q).map eO.hom)).mp (by simpa using h0)
    refine subsingleton_of_forall_eq 0 fun f => ?_
    have hSub1 : Subsingleton (triTan.obj₁ ⟶ (namedObj D hCore P.cohAll T (.O, 0))⟦p⟧) := by
      rw [hT1]; exact hSw4O p hp
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ triTan hTan (eqToHom hT2 ≫ f) (@Subsingleton.elim _ hSub1 _ _)
    have hg0 : g = 0 := by
      have hSub3 : Subsingleton (triTan.obj₃ ⟶ (namedObj D hCore P.cohAll T (.O, 0))⟦p⟧) := by
        rw [hT3]; exact hO1O p
      exact @Subsingleton.elim _ hSub3 g 0
    rw [hg0, comp_zero] at hg
    have h1 := congrArg (eqToHom hT2.symm ≫ ·) hg
    simpa [Category.assoc] using h1
  have hDim : Nonempty ((triExt.obj₃ ⟶ triExt.obj₁⟦(1 : ℤ)⟧) ≃ₗ[k] k) := by
    rw [hE1, hE3, ← hT2]
    have hO1 : ExtVanish triTan.obj₃ (namedObj D hCore P.cohAll T (.O, 0)) := by
      rw [hT3]
      exact P.bbw_irr_ext_vanish (.O, 1) (.O, 0) bbw_O1_O0
    have he : Nonempty ((triTan.obj₁ ⟶ (namedObj D hCore P.cohAll T (.O, 0))⟦(1 : ℤ)⟧) ≃ₗ[k] k) := by
      rw [hT1]
      obtain ⟨eO⟩ := namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.O, 0)
        (Combinatorics.mk 0 0 0 0 0 0) rfl (dom0 0)
      obtain ⟨e⟩ := (P.bbw_single_trivial_ext _ _ (domW4 (0 - 1)) (dom0 0)
        (tensorMinuscule (dualL (Combinatorics.mk 0 (0 - 1) 0 1 0 0)) (Combinatorics.mk 0 0 0 0 0 0))
        1 (Or.inl ⟨by unfold LeviMinuscule; decide, rfl⟩) bbw_Sw4_O0).1
      exact ⟨(CategoryTheory.Linear.homCongr k (Iso.refl _) ((shiftFunctor _ (1 : ℤ)).mapIso eO)).trans e⟩
    obtain ⟨e⟩ := he
    exact ⟨(extIsoLeft_of_third_zero k hTan hO1 1).trans e⟩
  have hEnd : IsExceptional k triExt.obj₁ := by rwa [hE1]
  obtain ⟨e⟩ := hEnd.1
  obtain ⟨d⟩ := hDim
  have hBij := Contact.boundary_bijective e d triExt.mor₃
    (fun he => hConn (he.trans (zero_eq_zero_hom D)))
  have hV := extVanish_left_of_connecting_bijective (W := triExt.obj₁) hExt
    hEnd.2 (by rw [hE1]; exact hC) hBij
  rwa [hE1, hE2] at hV

/-- **Derived from `[Har77, III.7]` / `[BK89]` Serre duality (`𝕊_X^{-1} = T^{11}[-21]`):**
`ExtVanish B A → ExtVanish (T^{11} A) B`! -/
lemma extVanish_serre_X (P : PrintedInputsThm11 D hCore T sigmaStar)
    {A B : BoundedCoherentDerived D.X.X} (hBA : ExtVanish B A) :
    ExtVanish (Nat.iterate T.functor.obj 11 A) B := by
  obtain ⟨eSerre, _⟩ := P.serre_X_inv_duality
  refine extVanish_iff_forall_eq_zero.mpr fun p f => ?_
  let f' : Nat.iterate T.functor.obj 11 A⟦(-21 : ℤ)⟧ ⟶ B⟦p - 21⟧ :=
    (shiftFunctor _ (-21 : ℤ)).map f ≫ (shiftFunctorAdd' _ p (-21) (p - 21) (by omega)).inv.app B
  have hSubDual : Subsingleton (Module.Dual k (B⟦p - 21⟧ ⟶ A)) := by
    have hBA' : Subsingleton (B⟦p - 21⟧ ⟶ A) := by
      refine subsingleton_of_forall_eq 0 fun g => ?_
      have h0 : g ≫ (shiftFunctorZero _ ℤ).inv.app A = 0 :=
        ((extVanish_iff_forall_eq_zero.mp (extVanish_shift_left (p - 21) hBA)) 0 _).trans (zero_eq_zero_hom D)
      exact (cancel_mono ((shiftFunctorZero _ ℤ).inv.app A)).mp (by simpa using h0)
    refine subsingleton_of_forall_eq 0 fun φ => LinearMap.ext fun x => ?_
    have hx0 : x = @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (@Preadditive.homGroup _ _ _ _ _).toZero) :=
      @Subsingleton.elim _ hBA' x _
    rw [hx0, φ.map_zero]; rfl
  have hf'_zero : f' = @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (@Preadditive.homGroup _ _ _ _ _).toZero) :=
    (eSerre A (B⟦p - 21⟧)).injective (@Subsingleton.elim _ hSubDual _ _)
  have h1 : (shiftFunctor _ (-21 : ℤ)).map f ≫
      (shiftFunctorAdd' _ p (-21) (p - 21) (by omega)).inv.app B = 0 :=
    hf'_zero.trans (preadd_zero_eq_hom_zero D)
  have h2 : (shiftFunctor _ (-21 : ℤ)).map f = 0 :=
    (cancel_mono ((shiftFunctorAdd' _ p (-21) (p - 21) (by omega)).inv.app B)).mp
      (h1.trans zero_comp.symm)
  exact (shiftFunctor _ (-21 : ℤ)).map_injective
    (h2.trans ((Functor.map_zero (shiftFunctor (BoundedCoherentDerived D.X.X) (-21 : ℤ)) _ _).symm.trans
      (by congr 1; exact zero_eq_zero_hom D)))

/-- In the M₂ monad, orthogonality to the middle term, the left endpoint,
and the middle cohomology implies orthogonality to the right endpoint.
For a critical source the left endpoint reduces to the next (regular) twist. -/
private theorem critical_via_M2 (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    (b : Kind) (t : ℤ) (lam : Wt) (hDom : IsLP2Dominant lam)
    (hwt : objWt (b, t) = some lam)
    (hO : extIrr (b, t) (.O, 0) = some [])
    (hEnd : extProfile (tensorList (dualL lam) adjFactors) = some [])
    (hNext : ExtVanish (namedObj D hCore P.cohAll T (b, t + 1))
      (namedObj D hCore P.cohAll T (.T, 0))) :
    ExtVanish (namedObj D hCore P.cohAll T (b, t)) (namedObj D hCore P.cohAll T (.T, 0)) := by
  let W := namedObj D hCore P.cohAll T (b, t)
  obtain ⟨Z, Mid, tri₁, tri₂, h₁, h11, h12, h13, hFilt, h₂, h21, h22, h23⟩ :=
    monad_M2_triangles D hCore T sigmaStar P hGeom 0
  have hMid : ExtVanish W Mid := by
    apply extVanish_right_of_hasFiniteFiltration hFilt
    intro g hg
    rw [(List.mem_replicate.mp hg).2]
    exact P.bbw_irr_ext_vanish _ _ hO
  have hLeft : ExtVanish W (namedObj D hCore P.cohAll T (.T, -1)) := by
    have hShift := extVanish_twistByInt D T (-1) hNext
    have e := namedObj_twist_iso D hCore T sigmaStar P b (-1) (t + 1)
    rw [show (-1 : ℤ) + (t + 1) = t by omega] at e
    exact extVanish_of_iso_right (namedObj_twist_iso D hCore T sigmaStar P .T (-1) 0)
      (extVanish_of_iso_left e hShift)
  have hAdj : ExtVanish W
      (irredObj D P.cohAll (Combinatorics.mk 1 (-1) 0 0 0 1) (domS16 (-1))) := by
    obtain ⟨e⟩ := namedObj_iso_irredObj D hCore T sigmaStar P hGeom (b, t) lam hwt hDom
    exact extVanish_of_iso_left e.symm
      (P.bbw_pair_vanish lam _ hDom (domS16 (-1)) _ (adjCover (dualL lam)) hEnd)
  have hZ : ExtVanish W Z := by
    rw [← h22]
    exact extVanish_right_of_distTriangle h₂ (by rwa [h21]) (by rwa [h23])
  rw [← h13]
  exact extVanish_third_right_of_distTriangle h₁ (by rwa [h11]) (by rwa [h12])

/-- For t ≥ 2 apply Serre duality to the already acyclic reverse pairing
at twist 11 − t. The remaining case t = 1 reduces to t = 2 by M₂. -/
private theorem line_to_extension_regular (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    (t : ℤ) (ht2 : 2 ≤ t) (ht10 : t ≤ 10) :
    ExtVanish (namedObj D hCore P.cohAll T (.O, t)) (namedObj D hCore P.cohAll T (.T, 0)) := by
  obtain ⟨e⟩ := namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.O, 0) _ rfl (dom0 0)
  have hGr : extProfile (fromGrT (Combinatorics.mk 0 0 0 0 0 0) (11 - t)) = some [] := by
    have hv := lemma_3_2_graded_proof.1 ⟨(10 - t).toNat, by omega⟩
    rwa [show ((10 - t).toNat : ℤ) + 1 = 11 - t by omega] at hv
  have hRev := extVanish_of_iso_right e.symm
    (extVanish_Ttilde_irred_of_fromGrT D hCore T sigmaStar P hGeom _ (dom0 0) (11 - t) hGr)
  have hF := extVanish_serre_X D hCore T sigmaStar P hRev
  have eF : Nat.iterate T.functor.obj 11 (namedObj D hCore P.cohAll T (.O, 0)) ≅
      namedObj D hCore P.cohAll T (.O, 11) := by
    have e11 := namedObj_twist_iso D hCore T sigmaStar P .O ((11 : ℕ) : ℤ) 0
    rw [twistByInt_ofNat, show ((11 : ℕ) : ℤ) + 0 = 11 by omega] at e11
    exact e11
  have hShift := extVanish_twistByInt D T (t - 11) (extVanish_of_iso_left eF hF)
  have eL := namedObj_twist_iso D hCore T sigmaStar P .O (t-11) 11
  have eR := namedObj_twist_iso D hCore T sigmaStar P .T (t-11) (11-t)
  rw [show t - 11 + 11 = t by omega] at eL
  rw [show t - 11 + (11-t) = 0 by omega] at eR
  exact extVanish_of_iso_right eR (extVanish_of_iso_left eL hShift)

theorem lemma_3_2_O_Ttilde (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    (t : ℤ) (ht1 : 1 ≤ t) (ht10 : t ≤ 10) :
    ExtVanish (namedObj D hCore P.cohAll T (.O, t)) (namedObj D hCore P.cohAll T (.T, 0)) := by
  by_cases h : t = 1
  · subst t
    exact critical_via_M2 D hCore T sigmaStar P hGeom .O 1 _ (dom0 1) rfl
      bbw_O1_O0 (by decide +kernel)
      (line_to_extension_regular D hCore T sigmaStar P hGeom 2 le_rfl (by decide))
  exact line_to_extension_regular D hCore T sigmaStar P hGeom t (by omega) ht10

theorem lemma_3_2_Ttilde_O (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    (t : ℤ) (ht0 : 0 ≤ t) (ht10 : t ≤ 10) :
    ExtVanish (namedObj D hCore P.cohAll T (.T, t)) (namedObj D hCore P.cohAll T (.O, 0)) := by
  by_cases h0 : t = 0
  · subst h0; exact lemma_3_2_Ttilde_O_zero D hCore T sigmaStar P hGeom
  · by_cases h10 : t = 10
    · subst h10
      have hO_Tm1 : ExtVanish (namedObj D hCore P.cohAll T (.O, 0)) (namedObj D hCore P.cohAll T (.T, -1)) := by
        have h := lemma_3_2_O_Ttilde D hCore T sigmaStar P hGeom 1 le_rfl (by decide)
        have hShift := extVanish_twistByInt D T (-1) h
        exact extVanish_of_iso_right (namedObj_twist_iso D hCore T sigmaStar P .T (-1) 0)
          (extVanish_of_iso_left (namedObj_twist_iso D hCore T sigmaStar P .O (-1) 1) hShift)
      have hSerre := extVanish_serre_X D hCore T sigmaStar P hO_Tm1
      have e10 : Nat.iterate T.functor.obj 11 (namedObj D hCore P.cohAll T (.T, -1)) ≅
          namedObj D hCore P.cohAll T (.T, 10) := by
        have htw := namedObj_twist_iso D hCore T sigmaStar P .T ((11 : ℕ) : ℤ) (-1)
        have hadd : ((11 : ℕ) : ℤ) + (-1) = 10 := by omega
        rw [hadd] at htw
        simpa only [twistByInt_ofNat] using htw
      exact extVanish_of_iso_left e10 hSerre
    · rcases namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.O, 0) (Combinatorics.mk 0 0 0 0 0 0) rfl (dom0 0) with ⟨eO⟩
      have hGr : extProfile (fromGrT (Combinatorics.mk 0 0 0 0 0 0) t) = some [] := by
        have hidx : (t - 1).toNat < 9 := by omega
        have hprof := lemma_3_2_graded_proof.1 ⟨(t - 1).toNat, hidx⟩
        have heq : ((t - 1).toNat : ℤ) + 1 = t := by omega
        rwa [heq] at hprof
      exact extVanish_of_iso_right eO.symm
        (extVanish_Ttilde_irred_of_fromGrT D hCore T sigmaStar P hGeom (Combinatorics.mk 0 0 0 0 0 0) (dom0 0) t hGr)

lemma lemma_3_2_Ttilde_Ttilde_mid (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    (t : ℤ) (ht2 : 2 ≤ t) (ht9 : t ≤ 9) :
    ExtVanish (namedObj D hCore P.cohAll T (.T, t)) (namedObj D hCore P.cohAll T (.T, 0)) := by
  have hidx : (t - 2).toNat < 8 := by omega
  have h3 := bbw_fromGrT_mid ⟨(t - 2).toNat, hidx⟩
  have heq : ((t - 2).toNat : ℤ) + 2 = t := by omega
  rw [heq] at h3
  obtain ⟨TX_0, hF1, hF2⟩ := contact_filtration_Ttilde D hCore T sigmaStar P hGeom 0
  have hO0 : ExtVanish (namedObj D hCore P.cohAll T (.T, t)) (namedObj D hCore P.cohAll T (.O, 0)) :=
    lemma_3_2_Ttilde_O D hCore T sigmaStar P hGeom t (by omega) (by omega)
  have hO1 : ExtVanish (namedObj D hCore P.cohAll T (.T, t)) (namedObj D hCore P.cohAll T (.O, 1)) := by
    rcases namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.O, 1) (Combinatorics.mk 0 1 0 0 0 0) rfl (dom0 1) with ⟨e⟩
    exact extVanish_of_iso_right e.symm
      (extVanish_Ttilde_irred_of_fromGrT D hCore T sigmaStar P hGeom (Combinatorics.mk 0 1 0 0 0 0) (dom0 1) t h3.2.2)
  have hSw4 : ExtVanish (namedObj D hCore P.cohAll T (.T, t))
      (irredObj D P.cohAll (Combinatorics.mk 0 (0 - 1) 0 1 0 0) (domW4 (0 - 1))) :=
    extVanish_Ttilde_irred_of_fromGrT D hCore T sigmaStar P hGeom (Combinatorics.mk 0 (-1) 0 1 0 0) (domW4 (-1)) t h3.2.1
  have hTX : ExtVanish (namedObj D hCore P.cohAll T (.T, t)) TX_0 :=
    extVanish_right_of_hasFiniteFiltration hF2 (by intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl <;> assumption)
  exact extVanish_right_of_hasFiniteFiltration hF1 (by intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl <;> assumption)

private theorem lemma_3_2_Ttilde_Ttilde_one (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar) :
    ExtVanish (namedObj D hCore P.cohAll T (.T, 1)) (namedObj D hCore P.cohAll T (.T, 0)) := by
  obtain ⟨Z2, Mid, tri1, tri2, hT1, h11, h12, h13, hMid, hT2, h21, h22, h23⟩ :=
    monad_M2_triangles D hCore T sigmaStar P hGeom 0
  have hMid0 : ExtVanish (namedObj D hCore P.cohAll T (.T, 1)) Mid :=
    extVanish_right_of_hasFiniteFiltration hMid fun g hg => by
      rw [List.mem_replicate] at hg; rw [hg.2]
      exact lemma_3_2_Ttilde_O D hCore T sigmaStar P hGeom 1 (by omega) (by omega)
  have hTT2 : ExtVanish (namedObj D hCore P.cohAll T (.T, 1)) (namedObj D hCore P.cohAll T (.T, -1)) := by
    have h2 : ExtVanish (twistByInt D T (1 - (-1)) (pureCohObj D.tildeTangent hCore.cohTtilde))
        (pureCohObj D.tildeTangent hCore.cohTtilde) := by
      have hraw := lemma_3_2_Ttilde_Ttilde_mid D hCore T sigmaStar P hGeom 2 (by omega) (by omega)
      simpa [namedObj, twistByInt_zero] using hraw
    exact extVanish_twist_diff D T 1 (-1) h2
  have hTSw1w6 : ExtVanish (namedObj D hCore P.cohAll T (.T, 1))
      (irredObj D P.cohAll (Combinatorics.mk 1 (0 - 1) 0 0 0 1) (domS16 (0 - 1))) :=
    extVanish_Ttilde_irred_of_fromGrT D hCore T sigmaStar P hGeom (Combinatorics.mk 1 (-1) 0 0 0 1) (domS16 (-1)) 1
      bbw_fromGrT_S16_1
  have hZ2 : ExtVanish (namedObj D hCore P.cohAll T (.T, 1)) Z2 := by
    rw [← h22]
    exact extVanish_right_of_distTriangle hT2 (by rwa [h21]) (by rwa [h23])
  refine extVanish_iff_forall_eq_zero.mpr fun p f => ?_
  have eIso := extIsoShiftOfDistTriangleMidZero k (W := namedObj D hCore P.cohAll T (.T, 1))
    hT1 (by rwa [h12]) p
  have hSub : Subsingleton (namedObj D hCore P.cohAll T (.T, 1) ⟶ tri1.obj₁⟦p + 1⟧) := by
    rw [h11]; exact hZ2 (p + 1)
  let f' : namedObj D hCore P.cohAll T (.T, 1) ⟶ tri1.obj₃⟦p⟧ :=
    f ≫ (shiftFunctor _ p).map (eqToHom h13.symm)
  have hf' : f' = @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (@Preadditive.homGroup _ _ _ _ _).toZero) :=
    eIso.injective (@Subsingleton.elim _ hSub _ _)
  let zFull : namedObj D hCore P.cohAll T (.T, 1) ⟶ (namedObj D hCore P.cohAll T (.T, 0))⟦p⟧ :=
    @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _
      (isBoundedCoherent D.X.X).instHasZeroMorphismsFullSubcategory _ _))
  have h1 : f ≫ (shiftFunctor _ p).map (eqToHom h13.symm) =
      zFull ≫ (shiftFunctor _ p).map (eqToHom h13.symm) := by
    change f' = zFull ≫ _
    rw [hf']
    have hzc : zFull ≫ (shiftFunctor _ p).map (eqToHom h13.symm) =
        @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _
          (isBoundedCoherent D.X.X).instHasZeroMorphismsFullSubcategory _ _)) :=
      @Limits.zero_comp _ _ (isBoundedCoherent D.X.X).instHasZeroMorphismsFullSubcategory _ _ _ _
    rw [hzc]
    exact preadd_zero_eq_hom_zero D
  have h2 : f = zFull := (cancel_mono ((shiftFunctor _ p).map (eqToHom h13.symm))).mp h1
  exact h2.trans (zero_eq_zero_hom D)

theorem lemma_3_2_Ttilde_Ttilde (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    (t : ℤ) (ht1 : 1 ≤ t) (ht10 : t ≤ 10) :
    ExtVanish (namedObj D hCore P.cohAll T (.T, t)) (namedObj D hCore P.cohAll T (.T, 0)) := by
  by_cases h1 : t = 1
  · subst h1; exact lemma_3_2_Ttilde_Ttilde_one D hCore T sigmaStar P hGeom
  · by_cases h10 : t = 10
    · subst h10
      -- Proved directly from Serre duality `𝕊_X^{-1} = T^{11}[-21]` + twist!
      have h10' := lemma_3_2_Ttilde_Ttilde_one D hCore T sigmaStar P hGeom
      have h0m1 : ExtVanish (namedObj D hCore P.cohAll T (.T, 0)) (namedObj D hCore P.cohAll T (.T, -1)) := by
        have htw := extVanish_twistByInt D T (-1) h10'
        have e1 : twistByInt D T (-1) (namedObj D hCore P.cohAll T (.T, 1)) ≅
            namedObj D hCore P.cohAll T (.T, 0) := by
          simpa using namedObj_twist_iso D hCore T sigmaStar P .T (-1) 1
        have e2 : twistByInt D T (-1) (namedObj D hCore P.cohAll T (.T, 0)) ≅
            namedObj D hCore P.cohAll T (.T, -1) := by
          simpa using namedObj_twist_iso D hCore T sigmaStar P .T (-1) 0
        exact extVanish_of_iso_right e2 (extVanish_of_iso_left e1 htw)
      have hSerre := extVanish_serre_X D hCore T sigmaStar P h0m1
      have e10 : Nat.iterate T.functor.obj 11 (namedObj D hCore P.cohAll T (.T, -1)) ≅
          namedObj D hCore P.cohAll T (.T, 10) := by
        have htw := namedObj_twist_iso D hCore T sigmaStar P .T ((11 : ℕ) : ℤ) (-1)
        have hadd : ((11 : ℕ) : ℤ) + (-1) = 10 := by omega
        rw [hadd] at htw
        simpa only [twistByInt_ofNat] using htw
      exact extVanish_of_iso_left e10 hSerre
    · exact lemma_3_2_Ttilde_Ttilde_mid D hCore T sigmaStar P hGeom t (by omega) (by omega)

theorem lemma_3_2_Ttilde_exceptional (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar) :
    IsExceptional k (namedObj D hCore P.cohAll T (.T, 0)) := by
  obtain ⟨Z2, Mid, tri1, tri2, hT1, h11, h12, h13, hMid, hT2, h21, h22, h23⟩ :=
    monad_M2_triangles D hCore T sigmaStar P hGeom 0
  set W := namedObj D hCore P.cohAll T (.T, 0)
  have hMid0 : ExtVanish W Mid :=
    extVanish_right_of_hasFiniteFiltration hMid fun g hg => by
      rw [List.mem_replicate] at hg; rw [hg.2]
      exact lemma_3_2_Ttilde_O D hCore T sigmaStar P hGeom 0 le_rfl (by omega)
  have hTT1 : ExtVanish W (namedObj D hCore P.cohAll T (.T, -1)) := by
    have h1 : ExtVanish (twistByInt D T (0 - (-1)) (pureCohObj D.tildeTangent hCore.cohTtilde))
        (pureCohObj D.tildeTangent hCore.cohTtilde) := by
      have hraw := lemma_3_2_Ttilde_Ttilde_one D hCore T sigmaStar P hGeom
      simpa [namedObj, twistByInt_zero] using hraw
    exact extVanish_twist_diff D T 0 (-1) h1
  have hZ2_iso : ∀ q : ℤ, Nonempty ((W ⟶ Z2⟦q⟧) ≃ₗ[k]
      (W ⟶ (irredObj D P.cohAll (Combinatorics.mk 1 (-1) 0 0 0 1) (domS16 (-1)))⟦q⟧)) := by
    intro q
    have hinv := inv_rot_of_distTriang tri2 hT2
    have h2 : ExtVanish W tri2.invRotate.obj₂ := by change ExtVanish W tri2.obj₁; rwa [h21]
    have e1 := extIsoShiftOfDistTriangleMidZero k (W := W) hinv h2 q
    have hobj3 : tri2.invRotate.obj₃ = Z2 := h22
    have hobj1 : tri2.invRotate.obj₁ = (irredObj D P.cohAll (Combinatorics.mk 1 (-1) 0 0 0 1) (domS16 (-1)))⟦(-1 : ℤ)⟧ := by
      change tri2.obj₃⟦(-1 : ℤ)⟧ = _; rw [h23]
      rfl
    let isoTarget : tri2.invRotate.obj₁⟦q + 1⟧ ≅
        (irredObj D P.cohAll (Combinatorics.mk 1 (-1) 0 0 0 1) (domS16 (-1)))⟦q⟧ :=
      (shiftFunctor _ (q + 1)).mapIso (eqToIso hobj1) ≪≫
        (shiftFunctorAdd' _ (-1) (q + 1) q (by omega)).symm.app _
    let e2 : (W ⟶ tri2.invRotate.obj₁⟦q + 1⟧) ≃ₗ[k]
        (W ⟶ (irredObj D P.cohAll (Combinatorics.mk 1 (-1) 0 0 0 1) (domS16 (-1)))⟦q⟧) :=
      { toFun := fun f => f ≫ isoTarget.hom
        invFun := fun g => g ≫ isoTarget.inv
        left_inv := fun f => by simp [Category.assoc]
        right_inv := fun g => by simp [Category.assoc]
        map_add' := fun f g => by simp [Preadditive.add_comp]
        map_smul' := fun c f => by simp [Linear.smul_comp] }
    let e0 : (W ⟶ Z2⟦q⟧) ≃ₗ[k] (W ⟶ tri2.invRotate.obj₃⟦q⟧) :=
      { toFun := fun f => f ≫ (shiftFunctor _ q).map (eqToHom hobj3.symm)
        invFun := fun g => g ≫ (shiftFunctor _ q).map (eqToHom hobj3)
        left_inv := fun f => by simp [Category.assoc, ← Functor.map_comp]
        right_inv := fun g => by simp [Category.assoc, ← Functor.map_comp]
        map_add' := fun f g => by simp [Preadditive.add_comp]
        map_smul' := fun c f => by simp [Linear.smul_comp] }
    exact ⟨e0.trans (e1.trans e2)⟩
  set S16 := irredObj D P.cohAll (Combinatorics.mk 1 (-1) 0 0 0 1) (domS16 (-1))
  have hO0_S16 : ExtVanish (namedObj D hCore P.cohAll T (.O, 0)) S16 := by
    rcases namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.O, 0) (Combinatorics.mk 0 0 0 0 0 0) rfl (dom0 0) with ⟨e⟩
    exact extVanish_of_iso_left e.symm (P.bbw_pair_vanish (Combinatorics.mk 0 0 0 0 0 0) (Combinatorics.mk 1 (-1) 0 0 0 1)
      (dom0 0) (domS16 (-1)) (tensorMinuscule (Combinatorics.mk 1 (-1) 0 0 0 1) (dualL (Combinatorics.mk 0 0 0 0 0 0))) (Or.inl (Or.inr ⟨by unfold LeviMinuscule; decide, rfl⟩)) bbw_O0_S16)
  have hO1_S16 : ExtVanish (namedObj D hCore P.cohAll T (.O, 1)) S16 := by
    rcases namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.O, 1) (Combinatorics.mk 0 1 0 0 0 0) rfl (dom0 1) with ⟨e⟩
    exact extVanish_of_iso_left e.symm (P.bbw_pair_vanish (Combinatorics.mk 0 1 0 0 0 0) (Combinatorics.mk 1 (-1) 0 0 0 1)
      (dom0 1) (domS16 (-1)) (tensorMinuscule (Combinatorics.mk 1 (-1) 0 0 0 1) (dualL (Combinatorics.mk 0 1 0 0 0 0))) (Or.inl (Or.inr ⟨by unfold LeviMinuscule; decide, rfl⟩)) bbw_O1_S16)
  have hSw4_S16 := P.bbw_single_trivial_ext (Combinatorics.mk 0 (-1) 0 1 0 0) (Combinatorics.mk 1 (-1) 0 0 0 1)
    (domW4 (-1)) (domS16 (-1)) (tensorMinuscule (Combinatorics.mk 1 (-1) 0 0 0 1) (dualL (Combinatorics.mk 0 (-1) 0 1 0 0)))
    1 (Or.inr ⟨by unfold LeviMinuscule; decide, rfl⟩) bbw_Sw4_S16
  obtain ⟨TX_0, triExt, triTan, hExt, hE1, hE2, hE3, hTan, hTan1, hT2, hT3, _⟩ :=
    contact_triangles D hCore T sigmaStar P hGeom 0
  have hW_S16 : ∀ q : ℤ, Nonempty ((W ⟶ S16⟦q⟧) ≃ₗ[k]
      (irredObj D P.cohAll (Combinatorics.mk 0 (-1) 0 1 0 0) (domW4 (-1)) ⟶ S16⟦q⟧)) := by
    intro q
    have hMapExt : Function.Bijective (fun f : triExt.obj₃ ⟶ S16⟦q⟧ => triExt.mor₂ ≫ f) := by
      constructor
      · intro f g hfg
        change triExt.mor₂ ≫ f = triExt.mor₂ ≫ g at hfg
        apply sub_eq_zero.mp
        have h0 : triExt.mor₂ ≫ (f - g) =
            @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (@Preadditive.homGroup _ _ _ _ _).toZero) := by
          rw [Preadditive.comp_sub, hfg, sub_self]
        obtain ⟨u, hu⟩ := Triangle.yoneda_exact₃ triExt hExt (f - g) (h0.trans (preadd_zero_eq_hom_zero D))
        have hSub : Subsingleton (triExt.obj₁⟦(1 : ℤ)⟧ ⟶ S16⟦q⟧) := by
          rw [hE1]; exact extVanish_shift_left 1 hO0_S16 q
        have hu0 : u = 0 := @Subsingleton.elim _ hSub u 0
        have hfg0 : f - g = 0 := by rw [hu, hu0, Limits.comp_zero]
        exact hfg0.trans (preadd_zero_eq_hom_zero D).symm
      · intro y
        have hSub : Subsingleton (triExt.obj₁ ⟶ S16⟦q⟧) := by rw [hE1]; exact hO0_S16 q
        obtain ⟨u, hu⟩ := Triangle.yoneda_exact₂ triExt hExt y (@Subsingleton.elim _ hSub _ _)
        exact ⟨u, hu.symm⟩
    let eExt : (triExt.obj₃ ⟶ S16⟦q⟧) ≃ₗ[k] (triExt.obj₂ ⟶ S16⟦q⟧) :=
      LinearEquiv.ofBijective
        { toFun := fun f => triExt.mor₂ ≫ f
          map_add' := fun _ _ => by simp [Preadditive.comp_add]
          map_smul' := fun _ _ => by simp [Linear.comp_smul] } hMapExt
    have hMapTan : Function.Bijective (fun f : triTan.obj₂ ⟶ S16⟦q⟧ => triTan.mor₁ ≫ f) := by
      constructor
      · intro f g hfg
        change triTan.mor₁ ≫ f = triTan.mor₁ ≫ g at hfg
        apply sub_eq_zero.mp
        have h0 : triTan.mor₁ ≫ (f - g) =
            @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (@Preadditive.homGroup _ _ _ _ _).toZero) := by
          rw [Preadditive.comp_sub, hfg, sub_self]
        obtain ⟨u, hu⟩ := Triangle.yoneda_exact₂ triTan hTan (f - g) (h0.trans (preadd_zero_eq_hom_zero D))
        have hSub : Subsingleton (triTan.obj₃ ⟶ S16⟦q⟧) := by rw [hT3]; exact hO1_S16 q
        have hu0 : u = 0 := @Subsingleton.elim _ hSub u 0
        have hfg0 : f - g = 0 := by rw [hu, hu0, Limits.comp_zero]
        exact hfg0.trans (preadd_zero_eq_hom_zero D).symm
      · intro y
        have hinv := inv_rot_of_distTriang triTan hTan
        have hSub : Subsingleton (triTan.obj₃⟦(-1 : ℤ)⟧ ⟶ S16⟦q⟧) := by
          rw [hT3]; exact extVanish_shift_left (-1) hO1_S16 q
        obtain ⟨u, hu⟩ := Triangle.yoneda_exact₂ triTan.invRotate hinv y (@Subsingleton.elim _ hSub _ _)
        exact ⟨u, hu.symm⟩
    let eTan : (triTan.obj₂ ⟶ S16⟦q⟧) ≃ₗ[k] (triTan.obj₁ ⟶ S16⟦q⟧) :=
      LinearEquiv.ofBijective
        { toFun := fun f => triTan.mor₁ ≫ f
          map_add' := fun _ _ => by simp [Preadditive.comp_add]
          map_smul' := fun _ _ => by simp [Linear.comp_smul] } hMapTan
    let eCast1 : (W ⟶ S16⟦q⟧) ≃ₗ[k] (triExt.obj₂ ⟶ S16⟦q⟧) :=
      { toFun := fun f => eqToHom hE2 ≫ f
        invFun := fun g => eqToHom hE2.symm ≫ g
        left_inv := fun f => by simp [Category.assoc]
        right_inv := fun g => by simp [Category.assoc]
        map_add' := fun _ _ => by simp [Preadditive.comp_add]
        map_smul' := fun _ _ => by simp [Linear.comp_smul] }
    let eCast2 : (triExt.obj₃ ⟶ S16⟦q⟧) ≃ₗ[k] (triTan.obj₂ ⟶ S16⟦q⟧) :=
      { toFun := fun f => eqToHom (hT2.trans hE3.symm) ≫ f
        invFun := fun g => eqToHom (hE3.trans hT2.symm) ≫ g
        left_inv := fun f => by simp [Category.assoc]
        right_inv := fun g => by simp [Category.assoc]
        map_add' := fun _ _ => by simp [Preadditive.comp_add]
        map_smul' := fun _ _ => by simp [Linear.comp_smul] }
    let eCast3 : (triTan.obj₁ ⟶ S16⟦q⟧) ≃ₗ[k]
        (irredObj D P.cohAll (Combinatorics.mk 0 (-1) 0 1 0 0) (domW4 (-1)) ⟶ S16⟦q⟧) :=
      { toFun := fun f => eqToHom hTan1.symm ≫ f
        invFun := fun g => eqToHom hTan1 ≫ g
        left_inv := fun f => by simp [Category.assoc]
        right_inv := fun g => by simp [Category.assoc]
        map_add' := fun _ _ => by simp [Preadditive.comp_add]
        map_smul' := fun _ _ => by simp [Linear.comp_smul] }
    exact ⟨eCast1.trans (eExt.symm.trans (eCast2.trans (eTan.trans eCast3)))⟩
  have hStep : ∀ p : ℤ, Nonempty ((W ⟶ W⟦p⟧) ≃ₗ[k]
      (irredObj D P.cohAll (Combinatorics.mk 0 (-1) 0 1 0 0) (domW4 (-1)) ⟶ S16⟦p + 1⟧)) := by
    intro p
    have eM2 := extIsoShiftOfDistTriangleMidZero k (W := W) hT1 (by rwa [h12]) p
    rcases hZ2_iso (p + 1) with ⟨eZ⟩
    rcases hW_S16 (p + 1) with ⟨eS⟩
    let eDom : (W ⟶ W⟦p⟧) ≃ₗ[k] (W ⟶ tri1.obj₃⟦p⟧) :=
      { toFun := fun f => f ≫ (shiftFunctor _ p).map (eqToHom h13.symm)
        invFun := fun g => g ≫ (shiftFunctor _ p).map (eqToHom h13)
        left_inv := fun f => by simp [Category.assoc, ← Functor.map_comp]
        right_inv := fun g => by simp [Category.assoc, ← Functor.map_comp]
        map_add' := fun _ _ => by simp [Preadditive.add_comp]
        map_smul' := fun _ _ => by simp [Linear.smul_comp] }
    let eCod : (W ⟶ tri1.obj₁⟦p + 1⟧) ≃ₗ[k] (W ⟶ Z2⟦p + 1⟧) :=
      { toFun := fun f => f ≫ (shiftFunctor _ (p + 1)).map (eqToHom h11)
        invFun := fun g => g ≫ (shiftFunctor _ (p + 1)).map (eqToHom h11.symm)
        left_inv := fun f => by simp [Category.assoc, ← Functor.map_comp]
        right_inv := fun g => by simp [Category.assoc, ← Functor.map_comp]
        map_add' := fun _ _ => by simp [Preadditive.add_comp]
        map_smul' := fun _ _ => by simp [Linear.smul_comp] }
    exact ⟨eDom.trans (eM2.trans (eCod.trans (eZ.trans eS)))⟩
  constructor
  · rcases hStep 0 with ⟨e0⟩
    rcases hSw4_S16.1 with ⟨ek⟩
    let eSh : (W ⟶ W) ≃ₗ[k] (W ⟶ W⟦(0 : ℤ)⟧) :=
      { toFun := fun f => f ≫ (shiftFunctorZero _ ℤ).inv.app W
        invFun := fun g => g ≫ (shiftFunctorZero _ ℤ).hom.app W
        left_inv := fun f => by simp [Category.assoc]
        right_inv := fun g => by simp [Category.assoc]
        map_add' := fun _ _ => by simp [Preadditive.add_comp]
        map_smul' := fun _ _ => by simp [Linear.smul_comp] }
    have h01 : ((0 : ℤ) + 1) = (1 : ℤ) := by omega
    let e01 : (irredObj D P.cohAll (Combinatorics.mk 0 (-1) 0 1 0 0) (domW4 (-1)) ⟶ S16⟦(0 : ℤ) + 1⟧) ≃ₗ[k]
        (irredObj D P.cohAll (Combinatorics.mk 0 (-1) 0 1 0 0) (domW4 (-1)) ⟶ S16⟦(1 : ℤ)⟧) :=
      { toFun := fun f => f ≫ eqToHom (by rw [h01])
        invFun := fun g => g ≫ eqToHom (by rw [h01])
        left_inv := fun f => by simp [Category.assoc]
        right_inv := fun g => by simp [Category.assoc]
        map_add' := fun _ _ => by simp [Preadditive.add_comp]
        map_smul' := fun _ _ => by simp [Linear.smul_comp] }
    exact ⟨eSh.trans (e0.trans (e01.trans ek))⟩
  · intro p hp
    rcases hStep p with ⟨ep⟩
    have hSub := hSw4_S16.2 (p + 1) (by omega)
    exact subsingleton_of_forall_eq 0 fun f => ep.injective (@Subsingleton.elim _ hSub _ _)

/-! ### 4. Lemma 3.3: Critical and Regular Vanishing Against `T̃_X` -/

theorem lemma_3_3_Ttilde_S1 (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    (a : ℕ) (ha1 : 1 ≤ a) (ha3 : a ≤ 3) (t : ℤ)
    (ht1 : 1 ≤ t) (ht_hi : t ≤ 10 ∨ (a = 2 ∧ t = 11) ∨ (a = 3 ∧ (t = 11 ∨ t = 12))) :
    ExtVanish (namedObj D hCore P.cohAll T (.T, t)) (namedObj D hCore P.cohAll T (.S1 a, 0)) := by
  have hGr : extProfile (fromGrT (Combinatorics.mk (a : ℤ) 0 0 0 0 0) t) = some [] := by
    rcases ht_hi with ht10 | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · have h1 := ((lemma_3_3_graded_proof ⟨a - 1, by omega⟩).1 ⟨(t - 1).toNat, by omega⟩).1
      have hEqA : ((a - 1 : ℕ) : ℤ) + 1 = (a : ℤ) := by omega
      have hEqT : ((t - 1).toNat : ℤ) + 1 = t := by omega
      rwa [hEqA, hEqT] at h1
    · exact bbw_fromGrT_S1_extra.1
    · exact bbw_fromGrT_S1_extra.2.1
    · exact bbw_fromGrT_S1_extra.2.2
  have hDom : IsLP2Dominant (Combinatorics.mk (a : ℤ) 0 0 0 0 0) :=
    isLP2Dominant_mk (a : ℤ) 0 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
  rcases namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.S1 a, 0) (Combinatorics.mk (a : ℤ) 0 0 0 0 0) rfl hDom with ⟨e⟩
  exact extVanish_of_iso_right e.symm
    (extVanish_Ttilde_irred_of_fromGrT D hCore T sigmaStar P hGeom _ hDom t hGr)

theorem lemma_3_3_Ttilde_S6 (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    (a : ℕ) (ha1 : 1 ≤ a) (ha3 : a ≤ 3) (t : ℤ) (ht1 : 1 ≤ t) (ht10 : t ≤ 10) :
    ExtVanish (namedObj D hCore P.cohAll T (.T, t)) (namedObj D hCore P.cohAll T (.S6 a, 0)) := by
  have hGr : extProfile (fromGrT (Combinatorics.mk 0 0 0 0 0 (a : ℤ)) t) = some [] := by
    have h1 := bbw_fromGrT_S6 ⟨a - 1, by omega⟩ ⟨(t - 1).toNat, by omega⟩
    have hEqA : ((a - 1 : ℕ) : ℤ) + 1 = (a : ℤ) := by omega
    have hEqT : ((t - 1).toNat : ℤ) + 1 = t := by omega
    rwa [hEqA, hEqT] at h1
  have hDom : IsLP2Dominant (Combinatorics.mk 0 0 0 0 0 (a : ℤ)) :=
    isLP2Dominant_mk 0 0 0 0 0 (a : ℤ) (by omega) (by omega) (by omega) (by omega) (by omega)
  rcases namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.S6 a, 0) (Combinatorics.mk 0 0 0 0 0 (a : ℤ)) rfl hDom with ⟨e⟩
  exact extVanish_of_iso_right e.symm
    (extVanish_Ttilde_irred_of_fromGrT D hCore T sigmaStar P hGeom _ hDom t hGr)

private theorem lemma_3_3_S1_Ttilde_regular (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    (a : ℕ) (ha1 : 1 ≤ a) (ha3 : a ≤ 3) (t : ℤ) (ht2 : 2 - (a : ℤ) ≤ t) (ht10 : t ≤ 10) :
    ExtVanish (namedObj D hCore P.cohAll T (.S1 a, t)) (namedObj D hCore P.cohAll T (.T, 0)) := by
  have hGr : extProfile (toGrT (Combinatorics.mk (a : ℤ) 0 0 0 0 0) t) = some [] := by
    have he_lt : (t + 2).toNat < 13 := by omega
    have hcond : 1 - ((a - 1 : ℕ) : ℤ) ≤ ((t + 2).toNat : ℤ) - 2 := by omega
    have h1 := ((lemma_3_3_graded_proof ⟨a - 1, by omega⟩).2.1 ⟨(t + 2).toNat, he_lt⟩ hcond).1
    have hEqA : ((a - 1 : ℕ) : ℤ) + 1 = (a : ℤ) := by omega
    have hEqT : ((t + 2).toNat : ℤ) - 2 = t := by omega
    rwa [hEqA, hEqT] at h1
  have hDom : IsLP2Dominant (Combinatorics.mk (a : ℤ) t 0 0 0 0) :=
    isLP2Dominant_mk (a : ℤ) t 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hDom0 : IsLP2Dominant (Combinatorics.mk (a : ℤ) 0 0 0 0 0) :=
    isLP2Dominant_mk (a : ℤ) 0 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
  have htw : twist t (Combinatorics.mk (a : ℤ) 0 0 0 0 0) = Combinatorics.mk (a : ℤ) t 0 0 0 0 := by
    funext j; fin_cases j <;> simp [twist, Combinatorics.mk]
  rcases namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.S1 a, t) (Combinatorics.mk (a : ℤ) t 0 0 0 0) rfl hDom with ⟨e⟩
  have hV := extVanish_irred_Ttilde_of_toGrT D hCore T sigmaStar P hGeom
    (Combinatorics.mk (a : ℤ) 0 0 0 0 0) hDom0 t (by rw [htw]; exact hDom) hGr
  exact extVanish_of_iso_left (eqToIso (pureCohObj_eq_of_eq (by
    show D.S_bundle (twist t (Combinatorics.mk (a : ℤ) 0 0 0 0 0)) _ =
      D.S_bundle (Combinatorics.mk (a : ℤ) t 0 0 0 0) _
    congr 1) _ _) ≪≫ e.symm) hV

private theorem lemma_3_3_S6_Ttilde_regular (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    (a : ℕ) (ha1 : 1 ≤ a) (ha3 : a ≤ 3) (t : ℤ) (ht2 : 2 - (a : ℤ) ≤ t) (ht10 : t ≤ 10) :
    ExtVanish (namedObj D hCore P.cohAll T (.S6 a, t)) (namedObj D hCore P.cohAll T (.T, 0)) := by
  have hGr : extProfile (toGrT (Combinatorics.mk 0 0 0 0 0 (a : ℤ)) t) = some [] := by
    have hidx : (t - (2 - (a : ℤ))).toNat < (a - 1) + 10 := by omega
    have h1 := bbw_toGrT_S6 ⟨a - 1, by omega⟩ ⟨(t - (2 - (a : ℤ))).toNat, hidx⟩
    have hEqA : ((a - 1 : ℕ) : ℤ) + 1 = (a : ℤ) := by omega
    have hEqT : ((t - (2 - (a : ℤ))).toNat : ℤ) - ((a - 1 : ℕ) : ℤ) + 1 = t := by omega
    rwa [hEqA, hEqT] at h1
  have hDom : IsLP2Dominant (Combinatorics.mk 0 t 0 0 0 (a : ℤ)) :=
    isLP2Dominant_mk 0 t 0 0 0 (a : ℤ) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hDom0 : IsLP2Dominant (Combinatorics.mk 0 0 0 0 0 (a : ℤ)) :=
    isLP2Dominant_mk 0 0 0 0 0 (a : ℤ) (by omega) (by omega) (by omega) (by omega) (by omega)
  have htw : twist t (Combinatorics.mk 0 0 0 0 0 (a : ℤ)) = Combinatorics.mk 0 t 0 0 0 (a : ℤ) := by
    funext j; fin_cases j <;> simp [twist, Combinatorics.mk]
  rcases namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.S6 a, t) (Combinatorics.mk 0 t 0 0 0 (a : ℤ)) rfl hDom with ⟨e⟩
  have hV := extVanish_irred_Ttilde_of_toGrT D hCore T sigmaStar P hGeom
    (Combinatorics.mk 0 0 0 0 0 (a : ℤ)) hDom0 t (by rw [htw]; exact hDom) hGr
  exact extVanish_of_iso_left (eqToIso (pureCohObj_eq_of_eq (by
    show D.S_bundle (twist t (Combinatorics.mk 0 0 0 0 0 (a : ℤ))) _ =
      D.S_bundle (Combinatorics.mk 0 t 0 0 0 (a : ℤ)) _
    congr 1) _ _) ≪≫ e.symm) hV

theorem lemma_3_3_S1_Ttilde (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    (a : ℕ) (ha1 : 1 ≤ a) (ha3 : a ≤ 3) (t : ℤ) (ht0 : 1 - (a : ℤ) ≤ t) (ht10 : t ≤ 10) :
    ExtVanish (namedObj D hCore P.cohAll T (.S1 a, t)) (namedObj D hCore P.cohAll T (.T, 0)) := by
  by_cases hcrit : t = 1 - (a : ℤ)
  · subst t
    have ha : a - 1 + 1 = a := by omega
    have haZ : ((a - 1 : ℕ) : ℤ) + 1 = (a : ℤ) := by omega
    refine critical_via_M2 D hCore T sigmaStar P hGeom (.S1 a) _
      (Combinatorics.mk (a : ℤ) (1 - (a : ℤ)) 0 0 0 0)
      (isLP2Dominant_mk _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl ?_ ?_ ?_
    · have h := bbw_crit_S1_O ⟨a - 1, by omega⟩
      rwa [ha] at h
    · have h := (critical_tensor_acyclic ⟨a - 1, by omega⟩).1
      rwa [haZ] at h
    · exact lemma_3_3_S1_Ttilde_regular D hCore T sigmaStar P hGeom a ha1 ha3 _ (by omega) (by omega)
  · exact lemma_3_3_S1_Ttilde_regular D hCore T sigmaStar P hGeom a ha1 ha3 _ (by omega) ht10

theorem lemma_3_3_S6_Ttilde (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    (a : ℕ) (ha1 : 1 ≤ a) (ha3 : a ≤ 3) (t : ℤ) (ht0 : 1 - (a : ℤ) ≤ t) (ht10 : t ≤ 10) :
    ExtVanish (namedObj D hCore P.cohAll T (.S6 a, t)) (namedObj D hCore P.cohAll T (.T, 0)) := by
  by_cases hcrit : t = 1 - (a : ℤ)
  · subst t
    have ha : a - 1 + 1 = a := by omega
    have haZ : ((a - 1 : ℕ) : ℤ) + 1 = (a : ℤ) := by omega
    refine critical_via_M2 D hCore T sigmaStar P hGeom (.S6 a) _
      (Combinatorics.mk 0 (1 - (a : ℤ)) 0 0 0 (a : ℤ))
      (isLP2Dominant_mk _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl ?_ ?_ ?_
    · have h := bbw_crit_S6_O ⟨a - 1, by omega⟩
      rwa [ha] at h
    · have h := (critical_tensor_acyclic ⟨a - 1, by omega⟩).2
      rwa [haZ] at h
    · exact lemma_3_3_S6_Ttilde_regular D hCore T sigmaStar P hGeom a ha1 ha3 _ (by omega) (by omega)
  · exact lemma_3_3_S6_Ttilde_regular D hCore T sigmaStar P hGeom a ha1 ha3 _ (by omega) ht10

/-- The actual connecting map is bijective when the middle term is orthogonal.
We record the map itself, without identifying a degree-zero shift with the identity. -/
theorem connecting_bijective_of_middle_orthogonal
    {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {W : C} {tri : Triangle C} (h : tri ∈ distTriang C)
    (hMid : ExtVanish W tri.obj₂) :
    Function.Bijective (fun f : W ⟶ tri.obj₃ => f ≫ tri.mor₃) := by
  constructor
  · intro f g heq
    have hz : (f - g) ≫ tri.mor₃ = 0 := by
      rw [Preadditive.sub_comp]
      exact sub_eq_zero.mpr heq
    obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₃ tri h (f - g) hz
    have hu0 : u ≫ (shiftFunctorZero C ℤ).inv.app tri.obj₂ = 0 :=
      extVanish_iff_forall_eq_zero.mp hMid 0 _
    have hu' : u = 0 := (cancel_mono ((shiftFunctorZero C ℤ).inv.app tri.obj₂)).mp
      (by simpa using hu0)
    apply sub_eq_zero.mp
    rw [hu, hu', zero_comp]
  · intro y
    obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₁ tri h y
      (extVanish_iff_forall_eq_zero.mp hMid 1 _)
    exact ⟨f, hf.symm⟩

/-- Lemma 3.3, in the form of the two connecting maps in the proof.
Both triangles must describe the same tangent object, with the specified
extension by the structure sheaf. Their existence is supplied by
`contact_triangles 0`. The two end objects of the contact triangle alone
would not determine its boundary map. -/
theorem lemma_3_3_nonlifting (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    {triExt triTan : Triangle (BoundedCoherentDerived D.X.X)}
    (hExt : triExt ∈ distTriang _) (hTan : triTan ∈ distTriang _)
    (hO : triExt.obj₁ = namedObj D hCore P.cohAll T (.O, 0))
    (hT : triExt.obj₂ = namedObj D hCore P.cohAll T (.T, 0))
    (hTX : triExt.obj₃ = triTan.obj₂)
    (a : ℕ) (ha1 : 1 ≤ a) (ha3 : a ≤ 3) :
    Function.Bijective (fun f : namedObj D hCore P.cohAll T (.S1 a, 1 - (a : ℤ)) ⟶ triTan.obj₃ =>
      f ≫ triTan.mor₃) ∧
    Function.Bijective (fun f : namedObj D hCore P.cohAll T (.S6 a, 1 - (a : ℤ)) ⟶ triTan.obj₃ =>
      f ≫ triTan.mor₃) := by
  have step (b : Kind) (h : extIrr (b, 1 - (a : ℤ)) (.O, 0) = some [])
      (hV : ExtVanish (namedObj D hCore P.cohAll T (b, 1 - (a : ℤ)))
        (namedObj D hCore P.cohAll T (.T, 0))) :
      Function.Bijective (fun f : namedObj D hCore P.cohAll T (b, 1 - (a : ℤ)) ⟶ triTan.obj₃ =>
        f ≫ triTan.mor₃) := by
    apply connecting_bijective_of_middle_orthogonal hTan
    rw [← hTX]
    exact extVanish_third_right_of_distTriangle hExt
      (by rw [hO]; exact P.bbw_irr_ext_vanish _ _ h) (by rwa [hT])
  have ha : a - 1 + 1 = a := by omega
  exact ⟨step (.S1 a) (by simpa only [ha] using bbw_crit_S1_O ⟨a-1, by omega⟩)
      (lemma_3_3_S1_Ttilde D hCore T sigmaStar P hGeom a ha1 ha3 _ le_rfl (by omega)),
    step (.S6 a) (by simpa only [ha] using bbw_crit_S6_O ⟨a-1, by omega⟩)
      (lemma_3_3_S6_Ttilde D hCore T sigmaStar P hGeom a ha1 ha3 _ le_rfl (by omega))⟩

/-! ### 5. Unified Pairwise Vanishing & Fast Indexing Lemmas -/

theorem namedObj_extVanish_of_pair (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    (X_obj Y_obj : Obj)
    (hIrr : (extSummands X_obj Y_obj).all (fun S => decide (extProfile S = some [])) = true)
    (hT : tTildePairOK X_obj Y_obj = true) :
    ExtVanish (namedObj D hCore P.cohAll T X_obj) (namedObj D hCore P.cohAll T Y_obj) := by
  rcases X_obj with ⟨kx, tx⟩
  rcases Y_obj with ⟨ky, ty⟩
  cases kx <;> cases ky
  all_goals try (
    dsimp only [extSummands, Option.all] at hIrr
    exact lemma_3_1_vanish D hCore T sigmaStar P _ _ (of_decide_eq_true hIrr))
  · dsimp only [tTildePairOK] at hT; simp only [decide_eq_true_eq] at hT
    have h0 : ExtVanish (twistByInt D T (tx - ty) (pureCohObj (structureSheaf D.X.X) hCore.cohO))
        (pureCohObj D.tildeTangent hCore.cohTtilde) := by
      simpa [namedObj, twistByInt_zero] using lemma_3_2_O_Ttilde D hCore T sigmaStar P hGeom (tx - ty) hT.1 hT.2
    exact extVanish_twist_diff D T tx ty h0
  · dsimp only [tTildePairOK] at hT; simp only [decide_eq_true_eq] at hT
    have h0 : ExtVanish (twistByInt D T (tx - ty) (pureCohObj D.tildeTangent hCore.cohTtilde))
        (pureCohObj (structureSheaf D.X.X) hCore.cohO) := by
      simpa [namedObj, twistByInt_zero] using lemma_3_2_Ttilde_O D hCore T sigmaStar P hGeom (tx - ty) hT.1 hT.2
    exact extVanish_twist_diff D T tx ty h0
  · dsimp only [tTildePairOK] at hT; simp only [decide_eq_true_eq] at hT
    have h0 : ExtVanish (twistByInt D T (tx - ty) (pureCohObj D.tildeTangent hCore.cohTtilde))
        (pureCohObj D.tildeTangent hCore.cohTtilde) := by
      simpa [namedObj, twistByInt_zero] using lemma_3_2_Ttilde_Ttilde D hCore T sigmaStar P hGeom (tx - ty) hT.1 hT.2
    exact extVanish_twist_diff D T tx ty h0
  · rename_i a
    dsimp only [tTildePairOK] at hT; simp only [decide_eq_true_eq] at hT
    have h0 : ExtVanish (twistByInt D T (tx - ty) (pureCohObj D.tildeTangent hCore.cohTtilde))
        (irredObj D P.cohAll (a • fundWeight 0) (isLP2Dominant_nsmul_omega1 a)) := by
      simpa only [namedObj, twistByInt_zero] using lemma_3_3_Ttilde_S1 D hCore T sigmaStar P hGeom a hT.1 hT.2.1 (tx - ty) hT.2.2.1 hT.2.2.2
    exact extVanish_twist_diff D T tx ty h0
  · rename_i a
    dsimp only [tTildePairOK] at hT; simp only [decide_eq_true_eq] at hT
    have h0 : ExtVanish (twistByInt D T (tx - ty) (pureCohObj D.tildeTangent hCore.cohTtilde))
        (irredObj D P.cohAll (a • fundWeight 5) (isLP2Dominant_nsmul_omega6 a)) := by
      simpa only [namedObj, twistByInt_zero] using lemma_3_3_Ttilde_S6 D hCore T sigmaStar P hGeom a hT.1 hT.2.1 (tx - ty) hT.2.2.1 hT.2.2.2
    exact extVanish_twist_diff D T tx ty h0
  · rename_i a
    dsimp only [tTildePairOK] at hT; simp only [decide_eq_true_eq] at hT
    have h0 : ExtVanish (twistByInt D T (tx - ty) (irredObj D P.cohAll (a • fundWeight 0) (isLP2Dominant_nsmul_omega1 a)))
        (pureCohObj D.tildeTangent hCore.cohTtilde) := by
      simpa only [namedObj, twistByInt_zero] using lemma_3_3_S1_Ttilde D hCore T sigmaStar P hGeom a hT.1 hT.2.1 (tx - ty) hT.2.2.1 hT.2.2.2
    exact extVanish_twist_diff D T tx ty h0
  · rename_i a
    dsimp only [tTildePairOK] at hT; simp only [decide_eq_true_eq] at hT
    have h0 : ExtVanish (twistByInt D T (tx - ty) (irredObj D P.cohAll (a • fundWeight 5) (isLP2Dominant_nsmul_omega6 a)))
        (pureCohObj D.tildeTangent hCore.cohTtilde) := by
      simpa only [namedObj, twistByInt_zero] using lemma_3_3_S6_Ttilde D hCore T sigmaStar P hGeom a hT.1 hT.2.1 (tx - ty) hT.2.2.1 hT.2.2.2
    exact extVanish_twist_diff D T tx ty h0

theorem namedObj_isExceptional_of_valid (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    [T.functor.Linear k] [T.inverse.Linear k]
    (X_obj : Obj)
    (hVal : match X_obj.1 with
      | .O | .T => True
      | .S1 a | .S6 a => 1 ≤ a ∧ a ≤ 3) :
    IsExceptional k (namedObj D hCore P.cohAll T X_obj) := by
  rcases X_obj with ⟨kind, t⟩
  cases kind with
  | O => exact P.bbw_irr_exceptional (.O, t) (Or.inl rfl)
  | T =>
    have h0 := lemma_3_2_Ttilde_exceptional D hCore T sigmaStar P hGeom
    simpa [namedObj, twistByInt_zero] using isExceptional_twistByInt D T t h0
  | S1 a => exact P.bbw_irr_exceptional (.S1 a, t) (Or.inr ⟨a, hVal.1, hVal.2, Or.inl rfl⟩)
  | S6 a => exact P.bbw_irr_exceptional (.S6 a, t) (Or.inr ⟨a, hVal.1, hVal.2, Or.inr rfl⟩)

/-- Uniform 6-case equality between `tw t (blockB0 p)` and `namedObj (B0[p], t)`. -/
lemma blockB0_tw_eq_namedObj (P : PrintedInputsThm11 D hCore T sigmaStar) (t : ℕ) (p : Fin 6) :
    Nat.iterate T.functor.obj t
      (blockB0 D
        (pureCohObj (structureSheaf D.X.X) hCore.cohO)
        (pureCohObj D.tildeTangent hCore.cohTtilde)
        (pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1)
        (pureCohObj (D.S_bundle (1 • fundWeight 5) (isLP2Dominant_nsmul_omega6 1)) hCore.cohSw6)
        (pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1)
        (pureCohObj (D.S_bundle (2 • fundWeight 5) (isLP2Dominant_nsmul_omega6 2)) hCore.cohS2w6) p) =
    namedObj D hCore P.cohAll T (B0[p.1]'(by rw [B0_length_eq]; exact p.2), (t : ℤ)) := by
  fin_cases p <;>
    simp only [blockB0, B0, namedObj, irredObj, twistByInt_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, List.getElem_cons_zero,
      List.getElem_cons_succ] <;>
    rfl

lemma N66_eq_namedObj (P : PrintedInputsThm11 D hCore T sigmaStar) (idx : Fin 66) :
    Nat.iterate T.functor.obj (idx.1 / 6)
      (blockB0 D
        (pureCohObj (structureSheaf D.X.X) hCore.cohO)
        (pureCohObj D.tildeTangent hCore.cohTtilde)
        (pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1)
        (pureCohObj (D.S_bundle (1 • fundWeight 5) (isLP2Dominant_nsmul_omega6 1)) hCore.cohSw6)
        (pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1)
        (pureCohObj (D.S_bundle (2 • fundWeight 5) (isLP2Dominant_nsmul_omega6 2)) hCore.cohS2w6)
        ⟨idx.1 % 6, Nat.mod_lt _ (by omega)⟩) =
    namedObj D hCore P.cohAll T (N66[idx.1]'(by rw [N66_length_eq]; exact idx.2)) := by
  rw [N66_getElem_eq idx]
  exact blockB0_tw_eq_namedObj D hCore T sigmaStar P (idx.1 / 6) ⟨idx.1 % 6, Nat.mod_lt _ (by omega)⟩

lemma collectionC1_eq_namedObj (P : PrintedInputsThm11 D hCore T sigmaStar) (idx : Fin 72) :
    collectionC1 D T
      (pureCohObj (structureSheaf D.X.X) hCore.cohO)
      (pureCohObj D.tildeTangent hCore.cohTtilde)
      (pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1)
      (pureCohObj (D.S_bundle (1 • fundWeight 5) (isLP2Dominant_nsmul_omega6 1)) hCore.cohSw6)
      (pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1)
      (pureCohObj (D.S_bundle (2 • fundWeight 5) (isLP2Dominant_nsmul_omega6 2)) hCore.cohS2w6)
      (pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1)
      (pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6) idx =
    namedObj D hCore P.cohAll T (C1[idx.1]'(by rw [C1_length_eq]; exact idx.2)) := by
  by_cases h30 : idx.1 < 30
  · rcases idx with ⟨n, hn⟩
    dsimp only at h30
    interval_cases n <;>
      simp only [collectionC1, C1, namedObj, irredObj, twistByInt_ofNat, twistByInt_zero,
        Nat.reduceLT, ↓reduceDIte, List.getElem_append_left, List.length_cons, List.length_nil,
        List.getElem_cons_zero, List.getElem_cons_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Function.iterate_zero, id_eq] <;>
      rfl
  · rw [C1_getElem_ge30_eq idx (by omega)]
    simp only [collectionC1, h30, ↓reduceDIte]
    exact blockB0_tw_eq_namedObj D hCore T sigmaStar P (4 + (idx.1 - 30) / 6)
      ⟨(idx.1 - 30) % 6, Nat.mod_lt _ (by omega)⟩

/-- Uniform 8-case iso matching `T^t(A'0 p)` with `namedObj (Aprime0[p] + t)`. -/
lemma Aprime0_tw_iso_namedObj (P : PrintedInputsThm11 D hCore T sigmaStar) (t : ℕ) (p : Fin 8) :
    let O_obj := pureCohObj (structureSheaf D.X.X) hCore.cohO
    let Ttilde_obj := pureCohObj D.tildeTangent hCore.cohTtilde
    let Sw1_obj := pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1
    let Sw6_obj := pureCohObj (D.S_bundle (1 • fundWeight 5) (isLP2Dominant_nsmul_omega6 1)) hCore.cohSw6
    let S2w1_obj := pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1
    let S2w6_obj := pureCohObj (D.S_bundle (2 • fundWeight 5) (isLP2Dominant_nsmul_omega6 2)) hCore.cohS2w6
    let S3w1_obj := pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1
    let S3w6_obj := pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6
    let A'0 : Fin 8 → BoundedCoherentDerived D.X.X :=
      ![ O_obj, Ttilde_obj, Sw6_obj, S2w6_obj, S3w6_obj,
         T.inverse.obj (T.inverse.obj S3w1_obj), T.inverse.obj S2w1_obj, Sw1_obj ]
    let o := Aprime0[p.1]'(by rw [Aprime0_length_eq]; exact p.2)
    Nonempty (Nat.iterate T.functor.obj t (A'0 p) ≅ namedObj D hCore P.cohAll T (o.1, o.2 + (t : ℤ))) := by
  intro O_obj Ttilde_obj Sw1_obj Sw6_obj S2w1_obj S2w6_obj S3w1_obj S3w6_obj A'0 o
  fin_cases p
  · exact ⟨eqToIso (by simp only [A'0, o, Aprime0, namedObj, twistByInt_ofNat, O_obj,
      Matrix.cons_val_zero, List.getElem_cons_zero, zero_add]; rfl)⟩
  · exact ⟨eqToIso (by simp only [A'0, o, Aprime0, namedObj, twistByInt_ofNat, Ttilde_obj,
      Matrix.cons_val_one, Matrix.cons_val_zero, List.getElem_cons_succ, List.getElem_cons_zero, zero_add]; rfl)⟩
  · exact ⟨eqToIso (by simp only [A'0, o, Aprime0, namedObj, irredObj, twistByInt_ofNat, Sw6_obj,
      Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero, List.getElem_cons_succ, List.getElem_cons_zero, zero_add]; rfl)⟩
  · exact ⟨eqToIso (by simp only [A'0, o, Aprime0, namedObj, irredObj, twistByInt_ofNat, S2w6_obj,
      Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero, List.getElem_cons_succ, List.getElem_cons_zero, zero_add]; rfl)⟩
  · exact ⟨eqToIso (by simp only [A'0, o, Aprime0, namedObj, irredObj, twistByInt_ofNat, S3w6_obj,
      Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero, List.getElem_cons_succ, List.getElem_cons_zero, zero_add]; rfl)⟩
  · have h := twistByInt_add_iso D T (t : ℤ) (-2) S3w1_obj
    have hadd : (t : ℤ) + (-2) = (-2 : ℤ) + (t : ℤ) := by omega
    rw [hadd] at h
    change Nonempty (Nat.iterate T.functor.obj t (T.inverse.obj (T.inverse.obj S3w1_obj)) ≅
      namedObj D hCore P.cohAll T (.S1 3, -2 + (t : ℤ)))
    exact ⟨by simpa only [namedObj, irredObj, twistByInt_ofNat, twistByInt_neg_two, S3w1_obj] using h⟩
  · have h := twistByInt_add_iso D T (t : ℤ) (-1) S2w1_obj
    have hadd : (t : ℤ) + (-1) = (-1 : ℤ) + (t : ℤ) := by omega
    rw [hadd] at h
    change Nonempty (Nat.iterate T.functor.obj t (T.inverse.obj S2w1_obj) ≅
      namedObj D hCore P.cohAll T (.S1 2, -1 + (t : ℤ)))
    exact ⟨by simpa only [namedObj, irredObj, twistByInt_ofNat, twistByInt_neg_one, S2w1_obj] using h⟩
  · exact ⟨eqToIso (by simp only [A'0, o, Aprime0, namedObj, irredObj, twistByInt_ofNat, Sw1_obj,
      Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero, List.getElem_cons_succ, List.getElem_cons_zero, zero_add]; rfl)⟩

/-- Uniform 6-case iso matching `T^t(B'0 p)` with `namedObj (Bprime0[p] + t)`. -/
lemma Bprime0_tw_iso_namedObj (P : PrintedInputsThm11 D hCore T sigmaStar) (t : ℕ) (p : Fin 6) :
    let O_obj := pureCohObj (structureSheaf D.X.X) hCore.cohO
    let Ttilde_obj := pureCohObj D.tildeTangent hCore.cohTtilde
    let Sw1_obj := pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1
    let Sw6_obj := pureCohObj (D.S_bundle (1 • fundWeight 5) (isLP2Dominant_nsmul_omega6 1)) hCore.cohSw6
    let S2w1_obj := pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1
    let S2w6_obj := pureCohObj (D.S_bundle (2 • fundWeight 5) (isLP2Dominant_nsmul_omega6 2)) hCore.cohS2w6
    let B'0 : Fin 6 → BoundedCoherentDerived D.X.X :=
      ![ O_obj, Ttilde_obj, Sw6_obj, S2w6_obj, T.inverse.obj S2w1_obj, Sw1_obj ]
    let o := Bprime0[p.1]'(by rw [Bprime0_length_eq]; exact p.2)
    Nonempty (Nat.iterate T.functor.obj t (B'0 p) ≅ namedObj D hCore P.cohAll T (o.1, o.2 + (t : ℤ))) := by
  intro O_obj Ttilde_obj Sw1_obj Sw6_obj S2w1_obj S2w6_obj B'0 o
  fin_cases p
  · exact ⟨eqToIso (by simp only [B'0, o, Bprime0, namedObj, twistByInt_ofNat, O_obj,
      Matrix.cons_val_zero, List.getElem_cons_zero, zero_add]; rfl)⟩
  · exact ⟨eqToIso (by simp only [B'0, o, Bprime0, namedObj, twistByInt_ofNat, Ttilde_obj,
      Matrix.cons_val_one, Matrix.cons_val_zero, List.getElem_cons_succ, List.getElem_cons_zero, zero_add]; rfl)⟩
  · exact ⟨eqToIso (by simp only [B'0, o, Bprime0, namedObj, irredObj, twistByInt_ofNat, Sw6_obj,
      Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero, List.getElem_cons_succ, List.getElem_cons_zero, zero_add]; rfl)⟩
  · exact ⟨eqToIso (by simp only [B'0, o, Bprime0, namedObj, irredObj, twistByInt_ofNat, S2w6_obj,
      Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero, List.getElem_cons_succ, List.getElem_cons_zero, zero_add]; rfl)⟩
  · have h := twistByInt_add_iso D T (t : ℤ) (-1) S2w1_obj
    have hadd : (t : ℤ) + (-1) = (-1 : ℤ) + (t : ℤ) := by omega
    rw [hadd] at h
    change Nonempty (Nat.iterate T.functor.obj t (T.inverse.obj S2w1_obj) ≅
      namedObj D hCore P.cohAll T (.S1 2, -1 + (t : ℤ)))
    exact ⟨by simpa only [namedObj, irredObj, twistByInt_ofNat, twistByInt_neg_one, S2w1_obj] using h⟩
  · exact ⟨eqToIso (by simp only [B'0, o, Bprime0, namedObj, irredObj, twistByInt_ofNat, Sw1_obj,
      Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero, List.getElem_cons_succ, List.getElem_cons_zero, zero_add]; rfl)⟩

/-! ### 6. Theorem 1.1(1), Exceptionality & Purity of `C1`, and Prefix-Truncated `A_mut` -/

/-- Fixed weights give fixed objects by the pullback identification. -/
private theorem sigma_fixed_irred (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar) (w : Wt) (hw : IsLP2Dominant w)
    (hs : sigmaWeight w = w) :
    Nonempty (sigmaStar.functor.obj (irredObj D P.cohAll w hw) ≅ irredObj D P.cohAll w hw) := by
  obtain ⟨e⟩ := hGeom.2.2.2 w hw (P.cohAll _ _) (P.cohAll _ _)
  exact ⟨e ≪≫ eqToIso (pureCohObj_eq_of_eq (by
    show D.S_bundle (sigmaWeight w) _ = D.S_bundle w _
    congr 1) _ _)⟩

private theorem sigma_fixed_line (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar) (t : ℤ) :
    let L := namedObj D hCore P.cohAll T (.O, t)
    Nonempty (sigmaStar.functor.obj L ≅ L) := by
  obtain ⟨e⟩ := namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.O, t) _ rfl (dom0 t)
  obtain ⟨es⟩ := sigma_fixed_irred D hCore T sigmaStar P hGeom _ (dom0 t) (by
    rw [← sigma_eq_sigmaWeight]; funext i; fin_cases i <;> rfl)
  exact ⟨sigmaStar.functor.mapIso e ≪≫ es ≪≫ e.symm⟩

set_option maxHeartbeats 450000 in
/-- The contact triangles are rigid by the vanishings of Lemma 3.2.
This proves invariance of the extension without assuming its uniqueness. -/
theorem sigma_fixed_extension (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar) :
    Nonempty (sigmaStar.functor.obj (pureCohObj D.tildeTangent hCore.cohTtilde) ≅
      pureCohObj D.tildeTangent hCore.cohTtilde) := by
  obtain ⟨TX, e, t, he, he1, he2, he3, ht, ht1, ht2, ht3, _⟩ :=
    contact_triangles D hCore T sigmaStar P hGeom 0
  have h1 : ExtVanish e.obj₂ e.obj₁ := by
    rw [he2, he1]
    exact lemma_3_2_Ttilde_O D hCore T sigmaStar P hGeom 0 le_rfl (by decide)
  have h2 : ExtVanish t.obj₃ t.obj₂ := by
    rw [ht3, ht2, ← he3]
    apply extVanish_third_right_of_distTriangle he
    · rw [he1]; exact P.bbw_irr_ext_vanish (.O, 1) (.O, 0) bbw_O1_O0
    · rw [he2]; exact lemma_3_2_O_Ttilde D hCore T sigmaStar P hGeom 1 le_rfl (by decide)
  have hFix := contactRigidity sigmaStar he ht (he3.trans ht2.symm)
    (by rw [he1]; exact sigma_fixed_line D hCore T sigmaStar P hGeom 0)
    (by rw [ht1]; exact sigma_fixed_irred D hCore T sigmaStar P hGeom _ (domW4 (0 - 1)) (by
      rw [← sigma_eq_sigmaWeight]; decide))
    (by rw [ht3]; exact sigma_fixed_line D hCore T sigmaStar P hGeom 1) h1 h2
  rw [he2] at hFix
  simpa only [namedObj, twistByInt_zero] using hFix

theorem theorem_1_1_part1 (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    [T.functor.Linear k] [T.inverse.Linear k] :
    let O_obj := pureCohObj (structureSheaf D.X.X) hCore.cohO
    let Ttilde_obj := pureCohObj D.tildeTangent hCore.cohTtilde
    let Sw1_obj := pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1
    let Sw6_obj := pureCohObj (D.S_bundle (1 • fundWeight 5) (isLP2Dominant_nsmul_omega6 1)) hCore.cohSw6
    let S2w1_obj := pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1
    let S2w6_obj := pureCohObj (D.S_bundle (2 • fundWeight 5) (isLP2Dominant_nsmul_omega6 2)) hCore.cohS2w6
    let B0_arr := blockB0 D O_obj Ttilde_obj Sw1_obj Sw6_obj S2w1_obj S2w6_obj
    let B0Span := triangulatedSpan (fun Y => ∃ i : Fin 6, Y = B0_arr i)
    let N := rectLefschetzSpan D T B0_arr
    IsAutoEquivInvariant sigmaStar B0Span ∧
    IsAutoEquivInvariant sigmaStar N ∧
    IsRectangularLefschetz T (fun _ : Fin 11 => B0Span) ∧
    IsExceptionalCollection k (fun idx : Fin 66 =>
      Nat.iterate T.functor.obj (idx.1 / 6) (B0_arr ⟨idx.1 % 6, Nat.mod_lt _ (by omega)⟩)) := by
  intro O_obj Ttilde_obj Sw1_obj Sw6_obj S2w1_obj S2w6_obj B0_arr B0Span N
  -- Prove the action and its inverse on the six generators. No assumption
  -- about the inverse on arbitrary objects of the derived category is needed.
  let perm : Fin 6 → Fin 6 := ![0, 1, 3, 2, 5, 4]
  have hPerm : ∀ i : Fin 6, perm (perm i) = i := by decide
  have hSigmaPerm : ∀ i : Fin 6, Nonempty (sigmaStar.functor.obj (B0_arr i) ≅ B0_arr (perm i)) := by
    intro i
    fin_cases i
    · have hO := sigma_fixed_line D hCore T sigmaStar P hGeom 0
      simp only [namedObj, twistByInt_zero] at hO
      exact hO
    · exact sigma_fixed_extension D hCore T sigmaStar P hGeom
    · have heq : sigmaWeight (1 • fundWeight 0) = 1 • fundWeight 5 := by
        rw [← sigma_eq_sigmaWeight]; funext j; fin_cases j <;> simp [sigma, fundWeight, Pi.single_apply]
      rcases hGeom.2.2.2 (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1) hCore.cohSw1
          (P.cohAll _ (isLP2Dominant_sigma _ (isLP2Dominant_nsmul_omega1 1))) with ⟨e⟩
      have eEq : pureCohObj (D.S_bundle (sigmaWeight (1 • fundWeight 0))
            (isLP2Dominant_sigma _ (isLP2Dominant_nsmul_omega1 1)))
            (P.cohAll _ (isLP2Dominant_sigma _ (isLP2Dominant_nsmul_omega1 1))) ≅ Sw6_obj :=
        eqToIso (pureCohObj_eq_of_eq (by
          show D.S_bundle (sigmaWeight (1 • fundWeight 0)) _ = D.S_bundle (1 • fundWeight 5) _
          congr 1) _ _)
      exact ⟨e ≪≫ eEq⟩
    · have heq : sigmaWeight (1 • fundWeight 5) = 1 • fundWeight 0 := by
        rw [← sigma_eq_sigmaWeight]; funext j; fin_cases j <;> simp [sigma, fundWeight, Pi.single_apply]
      rcases hGeom.2.2.2 (1 • fundWeight 5) (isLP2Dominant_nsmul_omega6 1) hCore.cohSw6
          (P.cohAll _ (isLP2Dominant_sigma _ (isLP2Dominant_nsmul_omega6 1))) with ⟨e⟩
      have eEq : pureCohObj (D.S_bundle (sigmaWeight (1 • fundWeight 5))
            (isLP2Dominant_sigma _ (isLP2Dominant_nsmul_omega6 1)))
            (P.cohAll _ (isLP2Dominant_sigma _ (isLP2Dominant_nsmul_omega6 1))) ≅ Sw1_obj :=
        eqToIso (pureCohObj_eq_of_eq (by
          show D.S_bundle (sigmaWeight (1 • fundWeight 5)) _ = D.S_bundle (1 • fundWeight 0) _
          congr 1) _ _)
      exact ⟨e ≪≫ eEq⟩
    · have heq : sigmaWeight (2 • fundWeight 0) = 2 • fundWeight 5 := by
        rw [← sigma_eq_sigmaWeight]; funext j; fin_cases j <;> simp [sigma, fundWeight, Pi.single_apply]
      rcases hGeom.2.2.2 (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2) hCore.cohS2w1
          (P.cohAll _ (isLP2Dominant_sigma _ (isLP2Dominant_nsmul_omega1 2))) with ⟨e⟩
      have eEq : pureCohObj (D.S_bundle (sigmaWeight (2 • fundWeight 0))
            (isLP2Dominant_sigma _ (isLP2Dominant_nsmul_omega1 2)))
            (P.cohAll _ (isLP2Dominant_sigma _ (isLP2Dominant_nsmul_omega1 2))) ≅ S2w6_obj :=
        eqToIso (pureCohObj_eq_of_eq (by
          show D.S_bundle (sigmaWeight (2 • fundWeight 0)) _ = D.S_bundle (2 • fundWeight 5) _
          congr 1) _ _)
      exact ⟨e ≪≫ eEq⟩
    · have heq : sigmaWeight (2 • fundWeight 5) = 2 • fundWeight 0 := by
        rw [← sigma_eq_sigmaWeight]; funext j; fin_cases j <;> simp [sigma, fundWeight, Pi.single_apply]
      rcases hGeom.2.2.2 (2 • fundWeight 5) (isLP2Dominant_nsmul_omega6 2) hCore.cohS2w6
          (P.cohAll _ (isLP2Dominant_sigma _ (isLP2Dominant_nsmul_omega6 2))) with ⟨e⟩
      have eEq : pureCohObj (D.S_bundle (sigmaWeight (2 • fundWeight 5))
            (isLP2Dominant_sigma _ (isLP2Dominant_nsmul_omega6 2)))
            (P.cohAll _ (isLP2Dominant_sigma _ (isLP2Dominant_nsmul_omega6 2))) ≅ S2w1_obj :=
        eqToIso (pureCohObj_eq_of_eq (by
          show D.S_bundle (sigmaWeight (2 • fundWeight 5)) _ = D.S_bundle (2 • fundWeight 0) _
          congr 1) _ _)
      exact ⟨e ≪≫ eEq⟩
  have hB0_fwd (i : Fin 6) : B0Span (sigmaStar.functor.obj (B0_arr i)) := by
    obtain ⟨e⟩ := hSigmaPerm i
    exact B0Span.prop_of_iso e.symm (le_triangulatedSpan _ _ ⟨perm i, rfl⟩)
  have hPre (i : Fin 6) : Nonempty (sigmaStar.functor.obj (B0_arr (perm i)) ≅ B0_arr i) := by
    have h := hSigmaPerm (perm i)
    rwa [hPerm i] at h
  have hB0_inv : IsAutoEquivInvariant sigmaStar B0Span :=
    isAutoEquivInvariant_triangulatedSpan sigmaStar _
      (fun _ ⟨i, hY⟩ => hY ▸ hB0_fwd i)
      (fun _ ⟨i, hY⟩ => by
        rw [hY]
        obtain ⟨e⟩ := hPre i
        exact B0Span.prop_of_iso (sigmaStar.unitIso.app _ ≪≫ sigmaStar.inverse.mapIso e)
          (le_triangulatedSpan _ _ ⟨perm i, rfl⟩))
  have hSigmaIter : ∀ (n : ℕ) (X : BoundedCoherentDerived D.X.X),
      Nonempty (sigmaStar.functor.obj (Nat.iterate T.functor.obj n X) ≅
        Nat.iterate T.functor.obj n (sigmaStar.functor.obj X)) := by
    intro n; induction n with
    | zero => intro X; exact ⟨Iso.refl _⟩
    | succ n ih =>
      intro X
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rcases P.sigma_comm_T (Nat.iterate T.functor.obj n X) with ⟨e1⟩
      rcases ih X with ⟨e2⟩
      exact ⟨e1 ≪≫ T.functor.mapIso e2⟩
  have hLiftN : ∀ (t : Fin 11) (Z : BoundedCoherentDerived D.X.X), B0Span Z →
      N (Nat.iterate T.functor.obj t.1 Z) := by
    intro t Z hZ
    have h1 : triangulatedSpan (fun Y => ∃ s, (∃ i : Fin 6, s = B0_arr i) ∧ Y = Nat.iterate T.functor.obj t.1 s)
        (Nat.iterate T.functor.obj t.1 Z) := by
      rw [← iterate_twistProp_triangulatedSpan]
      change Nat.iterate (twistProp T) t.1 B0Span (Nat.iterate T.functor.obj t.1 Z)
      have hSpan : triangulatedSpan B0Span = B0Span :=
        le_antisymm ((triangulatedSpan_le_iff (P := B0Span) (T := B0Span)).mpr le_rfl) (le_triangulatedSpan _)
      rw [← hSpan, iterate_twistProp_triangulatedSpan]
      exact le_triangulatedSpan _ _ ⟨Z, hZ, rfl⟩
    exact ((triangulatedSpan_le_iff (T := N)).mpr (by
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; exact le_triangulatedSpan _ _ ⟨t, j, rfl⟩)) _ h1
  have hN_inv : IsAutoEquivInvariant sigmaStar N := by
    refine isAutoEquivInvariant_triangulatedSpan sigmaStar _ ?_ ?_
    · rintro _ ⟨t, i, rfl⟩
      rcases hSigmaIter t.1 (B0_arr i) with ⟨e1⟩
      exact N.prop_of_iso e1.symm (hLiftN t _ (hB0_fwd i))
    · rintro _ ⟨t, i, rfl⟩
      obtain ⟨e⟩ := hPre i
      obtain ⟨e1⟩ := hSigmaIter t.1 (B0_arr (perm i))
      have e2 := e1 ≪≫ iterMapIso T.functor t.1 e
      exact N.prop_of_iso (sigmaStar.unitIso.app _ ≪≫ sigmaStar.inverse.mapIso e2)
        (le_triangulatedSpan _ _ ⟨t, perm i, rfl⟩)
  have hN66_exc : IsExceptionalCollection k (fun idx : Fin 66 =>
      Nat.iterate T.functor.obj (idx.1 / 6) (B0_arr ⟨idx.1 % 6, Nat.mod_lt _ (by omega)⟩)) := by
    have hVal : ∀ i : Fin 66,
        match (N66[i.1]'(by rw [N66_length_eq]; exact i.2)).1 with
        | .O | .T => True
        | .S1 a | .S6 a => 1 ≤ a ∧ a ≤ 3 := by
      have hAll : N66.all (fun o => match o.1 with | .O | .T => true | .S1 a | .S6 a => decide (1 ≤ a ∧ a ≤ 3)) = true := by
        decide
      intro i
      have hi := List.all_eq_true.mp hAll _ (List.getElem_mem (by rw [N66_length_eq]; exact i.2))
      cases h : (N66[i.1]'(by rw [N66_length_eq]; exact i.2)).1 <;> rw [h] at hi <;> simp_all
    refine ⟨fun i => ?_, fun i j hij n => ?_⟩
    · change IsExceptional k (Nat.iterate T.functor.obj (i.1 / 6) (blockB0 D _ _ _ _ _ _ ⟨i.1 % 6, _⟩))
      rw [N66_eq_namedObj D hCore T sigmaStar P i]
      exact namedObj_isExceptional_of_valid D hCore T sigmaStar P hGeom _ (hVal i)
    · change Subsingleton (Nat.iterate T.functor.obj (j.1 / 6) (blockB0 D _ _ _ _ _ _ ⟨j.1 % 6, _⟩) ⟶
        (Nat.iterate T.functor.obj (i.1 / 6) (blockB0 D _ _ _ _ _ _ ⟨i.1 % 6, _⟩))⟦n⟧)
      rw [N66_eq_namedObj D hCore T sigmaStar P i, N66_eq_namedObj D hCore T sigmaStar P j]
      have hIrr := N66_irreducible_pairs_proof ⟨i.1, by rw [N66_length_eq]; exact i.2⟩
        ⟨j.1, by rw [N66_length_eq]; exact j.2⟩ hij
      have hT := backward_tTilde_pairs_ok.2.1 ⟨i.1, by rw [N66_length_eq]; exact i.2⟩
        ⟨j.1, by rw [N66_length_eq]; exact j.2⟩ hij
      exact namedObj_extVanish_of_pair D hCore T sigmaStar P hGeom _ _ hIrr hT n
  have hRect : IsRectangularLefschetz T (fun _ : Fin 11 => B0Span) := by
    refine ⟨⟨fun _ _ _ => le_rfl, ?_⟩, fun _ _ => rfl⟩
    have hSemi := isSemiorthogonalSequence_triangulatedSpan
      (fun t : Fin 11 => fun Y => ∃ s, (∃ p : Fin 6, s = B0_arr p) ∧ Y = Nat.iterate T.functor.obj t.1 s)
      (by
        rintro t₁ t₂ hlt x y ⟨_, ⟨p₁, rfl⟩, rfl⟩ ⟨_, ⟨p₂, rfl⟩, rfl⟩
        have hlt66 : (⟨t₁.1 * 6 + p₁.1, by omega⟩ : Fin 66) < ⟨t₂.1 * 6 + p₂.1, by omega⟩ := by
          simp only [Fin.lt_def]; omega
        have hV := hN66_exc.2 ⟨t₁.1 * 6 + p₁.1, by omega⟩ ⟨t₂.1 * 6 + p₂.1, by omega⟩ hlt66
        have hd1 : (t₁.1 * 6 + p₁.1) / 6 = t₁.1 := by omega
        have hm1 : (t₁.1 * 6 + p₁.1) % 6 = p₁.1 := by omega
        have hd2 : (t₂.1 * 6 + p₂.1) / 6 = t₂.1 := by omega
        have hm2 : (t₂.1 * 6 + p₂.1) % 6 = p₂.1 := by omega
        intro n
        simpa [hd1, hm1, hd2, hm2] using hV n)
    intro t₁ t₂ hlt X Y hX hY n
    rw [iterate_twistProp_triangulatedSpan] at hX hY
    exact hSemi t₁ t₂ hlt X Y hX hY n
  exact ⟨hB0_inv, hN_inv, hRect, hN66_exc⟩

theorem C1_exceptional_and_pure (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    [T.functor.Linear k] [T.inverse.Linear k] :
    let O_obj := pureCohObj (structureSheaf D.X.X) hCore.cohO
    let Ttilde_obj := pureCohObj D.tildeTangent hCore.cohTtilde
    let Sw1_obj := pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1
    let Sw6_obj := pureCohObj (D.S_bundle (1 • fundWeight 5) (isLP2Dominant_nsmul_omega6 1)) hCore.cohSw6
    let S2w1_obj := pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1
    let S2w6_obj := pureCohObj (D.S_bundle (2 • fundWeight 5) (isLP2Dominant_nsmul_omega6 2)) hCore.cohS2w6
    let S3w1_obj := pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1
    let S3w6_obj := pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6
    let C1_col := collectionC1 D T O_obj Ttilde_obj Sw1_obj Sw6_obj S2w1_obj S2w6_obj S3w1_obj S3w6_obj
    IsExceptionalCollection k C1_col ∧
    ∀ idx : Fin 72,
      IsPureVectorBundle D.X.X (C1_col idx) ∧
      ∃ r : ℕ, r ≤ 56 ∧
        IsLocallyFreeOfRank
          (letI := schemeHasDerivedCategory D.X.X
           (DerivedCategory.homologyFunctor D.X.X.Modules 0).obj (C1_col idx).obj) r := by
  intro O_obj Ttilde_obj Sw1_obj Sw6_obj S2w1_obj S2w6_obj S3w1_obj S3w6_obj C1_col
  have hVal : ∀ i : Fin 72,
      match (C1[i.1]'(by rw [C1_length_eq]; exact i.2)).1 with
      | .O | .T => True
      | .S1 a | .S6 a => 1 ≤ a ∧ a ≤ 3 := by
    have hAll : C1.all (fun o => match o.1 with | .O | .T => true | .S1 a | .S6 a => decide (1 ≤ a ∧ a ≤ 3)) = true := by
      decide
    intro i
    have hi := List.all_eq_true.mp hAll _ (List.getElem_mem (by rw [C1_length_eq]; exact i.2))
    cases h : (C1[i.1]'(by rw [C1_length_eq]; exact i.2)).1 <;> rw [h] at hi <;> simp_all
  constructor
  · refine ⟨fun i => ?_, fun i j hij n => ?_⟩
    · dsimp only [C1_col]
      rw [collectionC1_eq_namedObj D hCore T sigmaStar P i]
      exact namedObj_isExceptional_of_valid D hCore T sigmaStar P hGeom _ (hVal i)
    · dsimp only [C1_col]
      rw [collectionC1_eq_namedObj D hCore T sigmaStar P i,
          collectionC1_eq_namedObj D hCore T sigmaStar P j]
      have hIrr := prop_3_4_irreducible_pairs_proof.1 ⟨i.1, by rw [C1_length_eq]; exact i.2⟩
        ⟨j.1, by rw [C1_length_eq]; exact j.2⟩ hij
      have hT := backward_tTilde_pairs_ok.1 ⟨i.1, by rw [C1_length_eq]; exact i.2⟩
        ⟨j.1, by rw [C1_length_eq]; exact j.2⟩ hij
      exact namedObj_extVanish_of_pair D hCore T sigmaStar P hGeom _ _ hIrr hT n
  · intro idx
    dsimp only [C1_col]
    rw [collectionC1_eq_namedObj D hCore T sigmaStar P idx]
    have hV := hVal idx
    rcases hEntry : C1[idx.1]'(by rw [C1_length_eq]; exact idx.2) with ⟨ek, et⟩
    rw [hEntry] at hV
    cases ek with
    | T =>
      have hP := contact_purity D hCore T sigmaStar P hGeom et
      exact ⟨⟨hP.1, 22, hP.2⟩, 22, by omega, hP.2⟩
    | O =>
      rcases namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.O, et) (Combinatorics.mk 0 et 0 0 0 0)
        rfl (dom0 et) with ⟨e⟩
      have hP := isPureVectorBundle_and_rank_of_iso_pureCohObj e (D.S_bundle_locallyFree _ _)
      have hrk : lp2Rank (Combinatorics.mk 0 et 0 0 0 0) = 1 := by
        change a5WeylDim 0 0 0 0 0 = 1; decide
      exact ⟨hP.1, lp2Rank (Combinatorics.mk 0 et 0 0 0 0), by omega, hP.2⟩
    | S1 a =>
      have hDom : IsLP2Dominant (Combinatorics.mk (a : ℤ) et 0 0 0 0) :=
        isLP2Dominant_mk (a : ℤ) et 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
      rcases namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.S1 a, et) (Combinatorics.mk (a : ℤ) et 0 0 0 0)
        rfl hDom with ⟨e⟩
      have hP := isPureVectorBundle_and_rank_of_iso_pureCohObj e (D.S_bundle_locallyFree _ _)
      have hrk : lp2Rank (Combinatorics.mk (a : ℤ) et 0 0 0 0) ≤ 56 := by
        have hcases : a = 1 ∨ a = 2 ∨ a = 3 := by omega
        rcases hcases with rfl | rfl | rfl
        · change a5WeylDim 1 0 0 0 0 ≤ 56; decide
        · change a5WeylDim 2 0 0 0 0 ≤ 56; decide
        · change a5WeylDim 3 0 0 0 0 ≤ 56; decide
      exact ⟨hP.1, lp2Rank (Combinatorics.mk (a : ℤ) et 0 0 0 0), hrk, hP.2⟩
    | S6 a =>
      have hDom : IsLP2Dominant (Combinatorics.mk 0 et 0 0 0 (a : ℤ)) :=
        isLP2Dominant_mk 0 et 0 0 0 (a : ℤ) (by omega) (by omega) (by omega) (by omega) (by omega)
      rcases namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.S6 a, et) (Combinatorics.mk 0 et 0 0 0 (a : ℤ))
        rfl hDom with ⟨e⟩
      have hP := isPureVectorBundle_and_rank_of_iso_pureCohObj e (D.S_bundle_locallyFree _ _)
      have hrk : lp2Rank (Combinatorics.mk 0 et 0 0 0 (a : ℤ)) ≤ 56 := by
        have hcases : a = 1 ∨ a = 2 ∨ a = 3 := by omega
        rcases hcases with rfl | rfl | rfl
        · change a5WeylDim 0 0 0 0 1 ≤ 56; decide
        · change a5WeylDim 0 0 0 0 2 ≤ 56; decide
        · change a5WeylDim 0 0 0 0 3 ≤ 56; decide
      exact ⟨hP.1, lp2Rank (Combinatorics.mk 0 et 0 0 0 (a : ℤ)), hrk, hP.2⟩

private theorem Lmin_flatten_exceptional (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    [T.functor.Linear k] [T.inverse.Linear k] :
    IsExceptionalCollection k
      (fun idx : Fin 72 => namedObj D hCore P.cohAll T (Lmin.flatten[idx.1]'(by rw [Lmin_flatten_length_eq]; exact idx.2))) := by
  have hVal : ∀ i : Fin 72,
      match (Lmin.flatten[i.1]'(by rw [Lmin_flatten_length_eq]; exact i.2)).1 with
      | .O | .T => True
      | .S1 a | .S6 a => 1 ≤ a ∧ a ≤ 3 := by
    intro i
    have hi := List.all_eq_true.mp Lmin_flatten_all_valid _ (List.getElem_mem (by rw [Lmin_flatten_length_eq]; exact i.2))
    cases h : (Lmin.flatten[i.1]'(by rw [Lmin_flatten_length_eq]; exact i.2)).1 <;> rw [h] at hi <;> simp_all
  refine ⟨fun i => namedObj_isExceptional_of_valid D hCore T sigmaStar P hGeom _ (hVal i),
    fun i j hij n => ?_⟩
  have hIrr := prop_3_4_irreducible_pairs_proof.2 ⟨i.1, by rw [Lmin_flatten_length_eq]; exact i.2⟩
    ⟨j.1, by rw [Lmin_flatten_length_eq]; exact j.2⟩ hij
  have hT := backward_tTilde_pairs_ok.2.2 ⟨i.1, by rw [Lmin_flatten_length_eq]; exact i.2⟩
    ⟨j.1, by rw [Lmin_flatten_length_eq]; exact j.2⟩ hij
  exact namedObj_extVanish_of_pair D hCore T sigmaStar P hGeom _ _ hIrr hT n

private lemma Lmin_posOf (P : PrintedInputsThm11 D hCore T sigmaStar) (t : Fin 11) (p : Fin 8)
    (hp : p.1 < supp86 t) :
    let O_obj := pureCohObj (structureSheaf D.X.X) hCore.cohO
    let Ttilde_obj := pureCohObj D.tildeTangent hCore.cohTtilde
    let Sw1_obj := pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1
    let Sw6_obj := pureCohObj (D.S_bundle (1 • fundWeight 5) (isLP2Dominant_nsmul_omega6 1)) hCore.cohSw6
    let S2w1_obj := pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1
    let S2w6_obj := pureCohObj (D.S_bundle (2 • fundWeight 5) (isLP2Dominant_nsmul_omega6 2)) hCore.cohS2w6
    let S3w1_obj := pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1
    let S3w6_obj := pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6
    let A'0 : Fin 8 → BoundedCoherentDerived D.X.X :=
      ![ O_obj, Ttilde_obj, Sw6_obj, S2w6_obj, S3w6_obj,
         T.inverse.obj (T.inverse.obj S3w1_obj), T.inverse.obj S2w1_obj, Sw1_obj ]
    let B'0 : Fin 6 → BoundedCoherentDerived D.X.X :=
      ![ O_obj, Ttilde_obj, Sw6_obj, S2w6_obj, T.inverse.obj S2w1_obj, Sw1_obj ]
    let flatIdx : ℕ := if t.1 < 3 then t.1 * 8 + p.1 else 24 + (t.1 - 3) * 6 + p.1
    flatIdx < 72 ∧
    Nonempty (Nat.iterate T.functor.obj t.1
      (if h : t.1 < 3 then A'0 p else B'0 ⟨p.1, by rw [supp86_eq_if, if_neg h] at hp; exact hp⟩) ≅
      namedObj D hCore P.cohAll T (Lmin.flatten[flatIdx]'(by
        rw [Lmin_flatten_length_eq]; dsimp [flatIdx]; rw [supp86_eq_if] at hp; split_ifs at hp ⊢ <;> omega))) := by
  intro O_obj Ttilde_obj Sw1_obj Sw6_obj S2w1_obj S2w6_obj S3w1_obj S3w6_obj A'0 B'0 flatIdx
  by_cases ht3 : t.1 < 3
  · have hflat : t.1 * 8 + p.1 < 72 := by omega
    have hlt24 : t.1 * 8 + p.1 < 24 := by omega
    refine ⟨by simpa [flatIdx, ht3] using hflat, ?_⟩
    simp only [flatIdx, ht3, ↓reduceIte, ↓reduceDIte]
    have hEq := Lmin_flatten_getElem_lt24 ⟨t.1 * 8 + p.1, hflat⟩ hlt24
    have hmod : (t.1 * 8 + p.1) % 8 = p.1 := by omega
    have hdiv : (t.1 * 8 + p.1) / 8 = t.1 := by omega
    rw [hEq]; simp only [hmod, hdiv]
    exact Aprime0_tw_iso_namedObj D hCore T sigmaStar P t.1 p
  · have hp6 : p.1 < 6 := by rw [supp86_eq_if, if_neg ht3] at hp; exact hp
    have hflat : 24 + (t.1 - 3) * 6 + p.1 < 72 := by omega
    have hge24 : 24 ≤ 24 + (t.1 - 3) * 6 + p.1 := by omega
    refine ⟨by simpa [flatIdx, ht3] using hflat, ?_⟩
    simp only [flatIdx, ht3, ↓reduceIte, ↓reduceDIte]
    have hEq := Lmin_flatten_getElem_ge24 ⟨24 + (t.1 - 3) * 6 + p.1, hflat⟩ hge24
    have hmod : (24 + (t.1 - 3) * 6 + p.1 - 24) % 6 = p.1 := by omega
    have hdiv : 3 + (24 + (t.1 - 3) * 6 + p.1 - 24) / 6 = t.1 := by omega
    rw [hEq]; simp only [hmod, hdiv]
    exact Bprime0_tw_iso_namedObj D hCore T sigmaStar P t.1 ⟨p.1, hp6⟩

private theorem Lmin_isLefschetz (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    [T.functor.Linear k] [T.inverse.Linear k] :
    let O_obj := pureCohObj (structureSheaf D.X.X) hCore.cohO
    let Ttilde_obj := pureCohObj D.tildeTangent hCore.cohTtilde
    let Sw1_obj := pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1
    let Sw6_obj := pureCohObj (D.S_bundle (1 • fundWeight 5) (isLP2Dominant_nsmul_omega6 1)) hCore.cohSw6
    let S2w1_obj := pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1
    let S2w6_obj := pureCohObj (D.S_bundle (2 • fundWeight 5) (isLP2Dominant_nsmul_omega6 2)) hCore.cohS2w6
    let S3w1_obj := pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1
    let S3w6_obj := pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6
    let A'0 : Fin 8 → BoundedCoherentDerived D.X.X :=
      ![ O_obj, Ttilde_obj, Sw6_obj, S2w6_obj, S3w6_obj,
         T.inverse.obj (T.inverse.obj S3w1_obj), T.inverse.obj S2w1_obj, Sw1_obj ]
    let B'0 : Fin 6 → BoundedCoherentDerived D.X.X :=
      ![ O_obj, Ttilde_obj, Sw6_obj, S2w6_obj, T.inverse.obj S2w1_obj, Sw1_obj ]
    let Lmin_dec : Fin 11 → ObjectProperty (BoundedCoherentDerived D.X.X) :=
      fun t => if t.1 < 3 then triangulatedSpan (fun Y => ∃ i : Fin 8, Y = A'0 i)
               else triangulatedSpan (fun Y => ∃ i : Fin 6, Y = B'0 i)
    IsLefschetzDecomposition T Lmin_dec := by
  intro O_obj Ttilde_obj Sw1_obj Sw6_obj S2w1_obj S2w6_obj S3w1_obj S3w6_obj A'0 B'0 Lmin_dec
  have hLmin_flat_exc := Lmin_flatten_exceptional D hCore T sigmaStar P hGeom
  constructor
  · intro i j hij
    by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
    · simp [Lmin_dec, hi, hj]
    · simp only [Lmin_dec, hi, hj, ↓reduceIte]
      exact (triangulatedSpan_le_iff (T := triangulatedSpan _)).mpr fun Y ⟨p, hY⟩ => by
        rw [hY]
        fin_cases p
        · exact le_triangulatedSpan _ _ ⟨0, rfl⟩
        · exact le_triangulatedSpan _ _ ⟨1, rfl⟩
        · exact le_triangulatedSpan _ _ ⟨2, rfl⟩
        · exact le_triangulatedSpan _ _ ⟨3, rfl⟩
        · exact le_triangulatedSpan _ _ ⟨6, rfl⟩
        · exact le_triangulatedSpan _ _ ⟨7, rfl⟩
    · omega
    · simp [Lmin_dec, hi, hj]
  · have hSemi := isSemiorthogonalSequence_triangulatedSpan
      (fun t : Fin 11 => fun Y => ∃ s,
        (if t.1 < 3 then ∃ i : Fin 8, s = A'0 i else ∃ i : Fin 6, s = B'0 i) ∧
        Y = Nat.iterate T.functor.obj t.1 s)
      (by
        rintro t₁ t₂ hlt _ _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩
        have getFlat : ∀ (t : Fin 11) (s : BoundedCoherentDerived D.X.X),
            (if t.1 < 3 then ∃ i : Fin 8, s = A'0 i else ∃ i : Fin 6, s = B'0 i) →
            ∃ p : Fin 8, ∃ hp : p.1 < supp86 t,
              let idx := if t.1 < 3 then t.1 * 8 + p.1 else 24 + (t.1 - 3) * 6 + p.1
              idx < 72 ∧
              Nonempty (Nat.iterate T.functor.obj t.1 s ≅
                namedObj D hCore P.cohAll T (Lmin.flatten[idx]'(by
                  rw [Lmin_flatten_length_eq]; dsimp [idx]; rw [supp86_eq_if] at hp; split_ifs at hp ⊢ <;> omega))) := by
          intro t s hs
          by_cases ht : t.1 < 3
          · simp only [ht, ↓reduceIte] at hs
            rcases hs with ⟨p, rfl⟩
            have hp : p.1 < supp86 t := by rw [supp86_eq_if, if_pos ht]; exact p.2
            obtain ⟨hidx, he⟩ := Lmin_posOf D hCore T sigmaStar P t p hp
            exact ⟨p, hp, hidx, by simpa only [ht, ↓reduceIte, ↓reduceDIte] using he⟩
          · simp only [ht, ↓reduceIte] at hs
            rcases hs with ⟨p, rfl⟩
            have hp : p.1 < supp86 t := by rw [supp86_eq_if, if_neg ht]; exact p.2
            obtain ⟨hidx, he⟩ := Lmin_posOf D hCore T sigmaStar P t ⟨p.1, by omega⟩ hp
            exact ⟨⟨p.1, by omega⟩, hp, hidx, by simpa only [ht, ↓reduceIte, ↓reduceDIte] using he⟩
        obtain ⟨p₁, hp₁, hidx₁, ⟨e₁⟩⟩ := getFlat t₁ _ hs₁
        obtain ⟨p₂, hp₂, hidx₂, ⟨e₂⟩⟩ := getFlat t₂ _ hs₂
        have hlt72 : (⟨if t₁.1 < 3 then t₁.1 * 8 + p₁.1 else 24 + (t₁.1 - 3) * 6 + p₁.1, hidx₁⟩ : Fin 72) <
            ⟨if t₂.1 < 3 then t₂.1 * 8 + p₂.1 else 24 + (t₂.1 - 3) * 6 + p₂.1, hidx₂⟩ := by
          simp only [Fin.lt_def]
          rw [supp86_eq_if] at hp₁ hp₂
          by_cases h1 : t₁.1 < 3 <;> by_cases h2 : t₂.1 < 3
          · simp only [h1, h2, ↓reduceIte] at hp₁ hp₂ ⊢; omega
          · simp only [h1, h2, ↓reduceIte] at hp₁ hp₂ ⊢; omega
          · omega
          · simp only [h1, h2, ↓reduceIte] at hp₁ hp₂ ⊢; omega
        have hV := hLmin_flat_exc.2 _ _ hlt72
        exact extVanish_of_iso_right e₁.symm (extVanish_of_iso_left e₂.symm hV))
    intro t₁ t₂ hlt X Y hX hY n
    have hX' : triangulatedSpan (fun Y => ∃ s,
        (if t₁.1 < 3 then ∃ i : Fin 8, s = A'0 i else ∃ i : Fin 6, s = B'0 i) ∧
        Y = Nat.iterate T.functor.obj t₁.1 s) X := by
      by_cases h1 : t₁.1 < 3 <;> simpa [Lmin_dec, h1, iterate_twistProp_triangulatedSpan] using hX
    have hY' : triangulatedSpan (fun Y => ∃ s,
        (if t₂.1 < 3 then ∃ i : Fin 8, s = A'0 i else ∃ i : Fin 6, s = B'0 i) ∧
        Y = Nat.iterate T.functor.obj t₂.1 s) Y := by
      by_cases h2 : t₂.1 < 3 <;> simpa [Lmin_dec, h2, iterate_twistProp_triangulatedSpan] using hY
    exact hSemi t₁ t₂ hlt X Y hX' hY' n

private theorem M8_isExceptional (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hH : LeftAdmissibleData (triangulatedSpan (fun Y =>
      Y = T.inverse.obj (pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1) ∨
      Y = pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1))) :
    let Sw1_obj := pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1
    let S2w1_obj := pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1
    let S3w1_obj := pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1
    let M8 := rightMutationObj hH (T.inverse.obj (T.inverse.obj S3w1_obj))
    IsExceptional k M8 ∧
    ∀ H, triangulatedSpan (fun Y => Y = T.inverse.obj S2w1_obj ∨ Y = Sw1_obj) H → ExtVanish M8 H := by
  intro Sw1_obj S2w1_obj S3w1_obj M8
  set V := T.inverse.obj (T.inverse.obj S3w1_obj)
  set triM8 := rightMutationTriangle hH V
  have hTriM8 : triM8 ∈ distTriang (BoundedCoherentDerived D.X.X) :=
    rightMutationTriangle_distinguished hH V
  have hHV_mem : triangulatedSpan (fun Y => Y = T.inverse.obj S2w1_obj ∨ Y = Sw1_obj) triM8.obj₃ :=
    (hH.leftAdj.obj V).property
  have hM8_orth_H : ∀ H, triangulatedSpan (fun Y => Y = T.inverse.obj S2w1_obj ∨ Y = Sw1_obj) H →
      ExtVanish M8 H := by
    intro H hHmem n
    refine subsingleton_of_forall_eq 0 fun f => ?_
    exact (rightMutationObj_mem_leftOrthogonal hH V f ((triangulatedSpan _).le_shift n H hHmem)).trans
      (zero_eq_zero_hom D)
  have hH_orth_V : ∀ H, triangulatedSpan (fun Y => Y = T.inverse.obj S2w1_obj ∨ Y = Sw1_obj) H →
      ExtVanish H V := by
    intro H hHmem
    exact ((triangulatedSpan_le_iff (T := leftOrthAllShifts V)).mpr (by
      rintro s (rfl | rfl)
      · change ExtVanish (T.inverse.obj S2w1_obj) V
        simpa only [namedObj, irredObj, twistByInt_neg_one, twistByInt_neg_two, S2w1_obj, S3w1_obj, V] using
          P.bbw_irr_ext_vanish (.S1 2, -1) (.S1 3, -2) bbw_H1_S3w1
      · change ExtVanish Sw1_obj V
        simpa only [namedObj, irredObj, twistByInt_zero, twistByInt_neg_two, Sw1_obj, S3w1_obj, V] using
          P.bbw_irr_ext_vanish (.S1 1, 0) (.S1 3, -2) bbw_H2_S3w1)) H hHmem
  have hV_exc : IsExceptional k V := by
    simpa only [namedObj, irredObj, twistByInt_neg_two, S3w1_obj, V] using
      P.bbw_irr_exceptional (.S1 3, -2) (Or.inr ⟨3, by omega, by omega, Or.inl rfl⟩)
  have hM8HV : ExtVanish M8 triM8.obj₃ := hM8_orth_H _ hHV_mem
  have hHVV : ExtVanish triM8.obj₃ V := hH_orth_V _ hHV_mem
  have hIso1 : ∀ n : ℤ, Nonempty ((M8 ⟶ M8⟦n⟧) ≃ₗ[k] (M8 ⟶ V⟦n⟧)) := by
    intro n
    have hrot := rot_of_distTriang triM8 hTriM8
    have eShift := extIsoShiftOfDistTriangleMidZero k (W := M8) hrot hM8HV (n - 1)
    let isoSrc : M8⟦n⟧ ≅ triM8.rotate.obj₃⟦n - 1⟧ :=
      (shiftFunctorAdd' _ 1 (n - 1) n (by omega)).app M8
    have hnn : (n - 1) + 1 = n := by omega
    let isoDst : triM8.rotate.obj₁⟦(n - 1) + 1⟧ ≅ V⟦n⟧ :=
      eqToIso (by rw [hnn]; rfl)
    let eL : (M8 ⟶ M8⟦n⟧) ≃ₗ[k] (M8 ⟶ triM8.rotate.obj₃⟦n - 1⟧) :=
      { toFun := fun f => f ≫ isoSrc.hom, invFun := fun g => g ≫ isoSrc.inv
        left_inv := fun f => by simp [Category.assoc], right_inv := fun g => by simp [Category.assoc]
        map_add' := fun _ _ => by simp [Preadditive.add_comp]
        map_smul' := fun _ _ => by simp [Linear.smul_comp] }
    let eR : (M8 ⟶ triM8.rotate.obj₁⟦(n - 1) + 1⟧) ≃ₗ[k] (M8 ⟶ V⟦n⟧) :=
      { toFun := fun f => f ≫ isoDst.hom, invFun := fun g => g ≫ isoDst.inv
        left_inv := fun f => by simp [Category.assoc], right_inv := fun g => by simp [Category.assoc]
        map_add' := fun _ _ => by simp [Preadditive.add_comp]
        map_smul' := fun _ _ => by simp [Linear.smul_comp] }
    exact ⟨eL.trans (eShift.trans eR)⟩
  have hIso2 : ∀ n : ℤ, Nonempty ((V ⟶ V⟦n⟧) ≃ₗ[k] (M8 ⟶ V⟦n⟧)) := by
    intro n
    have hBij : Function.Bijective (fun f : triM8.obj₂ ⟶ V⟦n⟧ => triM8.mor₁ ≫ f) := by
      constructor
      · intro f g hfg
        dsimp only at hfg
        apply sub_eq_zero.mp
        have h0 : triM8.mor₁ ≫ (f - g) =
            @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (@Preadditive.homGroup _ _ _ _ _).toZero) := by
          rw [Preadditive.comp_sub, hfg, sub_self]
        obtain ⟨u, hu⟩ := Triangle.yoneda_exact₂ triM8 hTriM8 (f - g) (h0.trans (preadd_zero_eq_hom_zero D))
        have hu0 : u = 0 := @Subsingleton.elim _ (hHVV n) u 0
        have hfg0 : f - g = 0 := by rw [hu, hu0, Limits.comp_zero]
        exact hfg0.trans (preadd_zero_eq_hom_zero D).symm
      · intro y
        have hinv := inv_rot_of_distTriang triM8 hTriM8
        have hSub : Subsingleton (triM8.obj₃⟦(-1 : ℤ)⟧ ⟶ V⟦n⟧) := extVanish_shift_left (-1) hHVV n
        obtain ⟨u, hu⟩ := Triangle.yoneda_exact₂ triM8.invRotate hinv y (@Subsingleton.elim _ hSub _ _)
        exact ⟨u, hu.symm⟩
    exact ⟨LinearEquiv.ofBijective
      { toFun := fun f => triM8.mor₁ ≫ f
        map_add' := fun _ _ => by simp [Preadditive.comp_add]
        map_smul' := fun c f => Linear.comp_smul _ _ _ _ c f } hBij⟩
  refine ⟨⟨?_, ?_⟩, hM8_orth_H⟩
  · rcases hIso1 0 with ⟨e1⟩; rcases hIso2 0 with ⟨e2⟩; rcases hV_exc.1 with ⟨eV⟩
    let eShM : (M8 ⟶ M8) ≃ₗ[k] (M8 ⟶ M8⟦(0 : ℤ)⟧) :=
      { toFun := fun f => f ≫ (shiftFunctorZero _ ℤ).inv.app M8
        invFun := fun g => g ≫ (shiftFunctorZero _ ℤ).hom.app M8
        left_inv := fun f => by simp [Category.assoc], right_inv := fun g => by simp [Category.assoc]
        map_add' := fun _ _ => by simp [Preadditive.add_comp]
        map_smul' := fun _ _ => by simp [Linear.smul_comp] }
    let eShV : (V ⟶ V⟦(0 : ℤ)⟧) ≃ₗ[k] (V ⟶ V) :=
      { toFun := fun f => f ≫ (shiftFunctorZero _ ℤ).hom.app V
        invFun := fun g => g ≫ (shiftFunctorZero _ ℤ).inv.app V
        left_inv := fun f => by simp [Category.assoc], right_inv := fun g => by simp [Category.assoc]
        map_add' := fun _ _ => by simp [Preadditive.add_comp]
        map_smul' := fun _ _ => by simp [Linear.smul_comp] }
    exact ⟨eShM.trans (e1.trans (e2.symm.trans (eShV.trans eV)))⟩
  · intro n hn
    rcases hIso1 n with ⟨e1⟩; rcases hIso2 n with ⟨e2⟩
    have hSub := hV_exc.2 n hn
    exact subsingleton_of_forall_eq 0 fun f =>
      e1.injective (e2.symm.injective (@Subsingleton.elim _ hSub _ _))

private theorem Amut_M7_iso (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hH : LeftAdmissibleData (triangulatedSpan (fun Y =>
      Y = T.inverse.obj (pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1) ∨
      Y = pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1))) :
    let Sw1_obj := pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1
    let S2w1_obj := pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1
    let S3w6_obj := pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6
    let M7 := rightMutationObj hH S3w6_obj
    Nonempty (M7 ≅ S3w6_obj) ∧
    (∀ s, (s = T.inverse.obj S2w1_obj ∨ s = Sw1_obj) → ExtVanish S3w6_obj s) := by
  intro Sw1_obj S2w1_obj S3w6_obj M7
  have hS3w6_orth_H : ∀ s, (s = T.inverse.obj S2w1_obj ∨ s = Sw1_obj) → ExtVanish S3w6_obj s := by
    rintro s (rfl | rfl)
    · simpa only [namedObj, irredObj, twistByInt_zero, twistByInt_neg_one, S3w6_obj, S2w1_obj] using
        P.bbw_irr_ext_vanish (.S6 3, 0) (.S1 2, -1) bbw_S3w6_H1
    · simpa only [namedObj, irredObj, twistByInt_zero, S3w6_obj, Sw1_obj] using
        P.bbw_irr_ext_vanish (.S6 3, 0) (.S1 1, 0) bbw_S3w6_H2
  exact ⟨rightMutationObj_iso_of_extVanish_generators hH hS3w6_orth_H, hS3w6_orth_H⟩

private theorem Amut_exc0 (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    (hH : LeftAdmissibleData (triangulatedSpan (fun Y =>
      Y = T.inverse.obj (pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1) ∨
      Y = pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1))) :
    let O_obj := pureCohObj (structureSheaf D.X.X) hCore.cohO
    let Ttilde_obj := pureCohObj D.tildeTangent hCore.cohTtilde
    let Sw1_obj := pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1
    let Sw6_obj := pureCohObj (D.S_bundle (1 • fundWeight 5) (isLP2Dominant_nsmul_omega6 1)) hCore.cohSw6
    let S2w1_obj := pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1
    let S2w6_obj := pureCohObj (D.S_bundle (2 • fundWeight 5) (isLP2Dominant_nsmul_omega6 2)) hCore.cohS2w6
    let S3w1_obj := pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1
    let S3w6_obj := pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6
    let M7 := rightMutationObj hH S3w6_obj
    let M8 := rightMutationObj hH (T.inverse.obj (T.inverse.obj S3w1_obj))
    let A_mut : Fin 8 → BoundedCoherentDerived D.X.X :=
      ![ O_obj, Ttilde_obj, Sw6_obj, S2w6_obj, T.inverse.obj S2w1_obj, Sw1_obj, M7, M8 ]
    ∀ p : Fin 8, IsExceptional k (A_mut p) := by
  intro O_obj Ttilde_obj Sw1_obj Sw6_obj S2w1_obj S2w6_obj S3w1_obj S3w6_obj M7 M8 A_mut p
  have hM7 := (Amut_M7_iso D hCore T sigmaStar P hH).1
  have hM8_exc := (M8_isExceptional D hCore T sigmaStar P hH).1
  fin_cases p
  · change IsExceptional k O_obj
    simpa only [O_obj, namedObj, twistByInt_zero] using P.bbw_irr_exceptional (.O, 0) (Or.inl rfl)
  · change IsExceptional k Ttilde_obj
    simpa only [Ttilde_obj, namedObj, twistByInt_zero] using lemma_3_2_Ttilde_exceptional D hCore T sigmaStar P hGeom
  · change IsExceptional k Sw6_obj
    simpa only [Sw6_obj, namedObj, irredObj, twistByInt_zero] using
      P.bbw_irr_exceptional (.S6 1, 0) (Or.inr ⟨1, by omega, by omega, Or.inr rfl⟩)
  · change IsExceptional k S2w6_obj
    simpa only [S2w6_obj, namedObj, irredObj, twistByInt_zero] using
      P.bbw_irr_exceptional (.S6 2, 0) (Or.inr ⟨2, by omega, by omega, Or.inr rfl⟩)
  · change IsExceptional k (T.inverse.obj S2w1_obj)
    simpa only [S2w1_obj, namedObj, irredObj, twistByInt_neg_one] using
      P.bbw_irr_exceptional (.S1 2, -1) (Or.inr ⟨2, by omega, by omega, Or.inl rfl⟩)
  · change IsExceptional k Sw1_obj
    simpa only [Sw1_obj, namedObj, irredObj, twistByInt_zero] using
      P.bbw_irr_exceptional (.S1 1, 0) (Or.inr ⟨1, by omega, by omega, Or.inl rfl⟩)
  · change IsExceptional k M7
    rcases hM7 with ⟨e7⟩
    have hS3w6 : IsExceptional k S3w6_obj := by
      simpa only [S3w6_obj, namedObj, irredObj, twistByInt_zero] using
        P.bbw_irr_exceptional (.S6 3, 0) (Or.inr ⟨3, by omega, by omega, Or.inr rfl⟩)
    exact isExceptional_of_iso D e7.symm hS3w6
  · change IsExceptional k M8; exact hM8_exc

private theorem A0_orth_pair (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    [T.functor.Linear k] [T.inverse.Linear k] :
    let O_obj := pureCohObj (structureSheaf D.X.X) hCore.cohO
    let Ttilde_obj := pureCohObj D.tildeTangent hCore.cohTtilde
    let Sw1_obj := pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1
    let Sw6_obj := pureCohObj (D.S_bundle (1 • fundWeight 5) (isLP2Dominant_nsmul_omega6 1)) hCore.cohSw6
    let S2w1_obj := pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1
    let S2w6_obj := pureCohObj (D.S_bundle (2 • fundWeight 5) (isLP2Dominant_nsmul_omega6 2)) hCore.cohS2w6
    let S3w1_obj := pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1
    let S3w6_obj := pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6
    let A'0 : Fin 8 → BoundedCoherentDerived D.X.X :=
      ![ O_obj, Ttilde_obj, Sw6_obj, S2w6_obj, S3w6_obj,
         T.inverse.obj (T.inverse.obj S3w1_obj), T.inverse.obj S2w1_obj, Sw1_obj ]
    ∀ i j : Fin 8, i < j → ExtVanish (A'0 j) (A'0 i) := by
  intro O_obj Ttilde_obj Sw1_obj Sw6_obj S2w1_obj S2w6_obj S3w1_obj S3w6_obj A'0 i j hij
  have hLmin_flat_exc := Lmin_flatten_exceptional D hCore T sigmaStar P hGeom
  have hA0_iso : ∀ m : Fin 8,
      Nonempty (A'0 m ≅ namedObj D hCore P.cohAll T (Lmin.flatten[m.1]'(by rw [Lmin_flatten_length_eq]; omega))) := by
    intro m
    have hEq := Lmin_flatten_getElem_lt24 ⟨m.1, by omega⟩ (by dsimp; omega)
    have hmod : m.1 % 8 = m.1 := Nat.mod_eq_of_lt m.2
    have hdiv : m.1 / 8 = 0 := Nat.div_eq_of_lt m.2
    rw [hEq]
    simp only [hmod, hdiv]
    exact Aprime0_tw_iso_namedObj D hCore T sigmaStar P 0 m
  have hV := hLmin_flat_exc.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij
  rcases hA0_iso i with ⟨ei⟩
  rcases hA0_iso j with ⟨ej⟩
  exact extVanish_of_iso_right ei.symm (extVanish_of_iso_left ej.symm hV)

private theorem Amut_orth0 (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    [T.functor.Linear k] [T.inverse.Linear k]
    (hH : LeftAdmissibleData (triangulatedSpan (fun Y =>
      Y = T.inverse.obj (pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1) ∨
      Y = pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1))) :
    let O_obj := pureCohObj (structureSheaf D.X.X) hCore.cohO
    let Ttilde_obj := pureCohObj D.tildeTangent hCore.cohTtilde
    let Sw1_obj := pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1
    let Sw6_obj := pureCohObj (D.S_bundle (1 • fundWeight 5) (isLP2Dominant_nsmul_omega6 1)) hCore.cohSw6
    let S2w1_obj := pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1
    let S2w6_obj := pureCohObj (D.S_bundle (2 • fundWeight 5) (isLP2Dominant_nsmul_omega6 2)) hCore.cohS2w6
    let S3w1_obj := pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1
    let S3w6_obj := pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6
    let M7 := rightMutationObj hH S3w6_obj
    let M8 := rightMutationObj hH (T.inverse.obj (T.inverse.obj S3w1_obj))
    let A_mut : Fin 8 → BoundedCoherentDerived D.X.X :=
      ![ O_obj, Ttilde_obj, Sw6_obj, S2w6_obj, T.inverse.obj S2w1_obj, Sw1_obj, M7, M8 ]
    ∀ p₁ p₂ : Fin 8, p₁ < p₂ → ExtVanish (A_mut p₂) (A_mut p₁) := by
  intro O_obj Ttilde_obj Sw1_obj Sw6_obj S2w1_obj S2w6_obj S3w1_obj S3w6_obj M7 M8 A_mut
  have hA0 := A0_orth_pair D hCore T sigmaStar P hGeom
  obtain ⟨⟨e7⟩, hS3w6_orth_H⟩ := Amut_M7_iso D hCore T sigmaStar P hH
  have hM8_orth_H := (M8_isExceptional D hCore T sigmaStar P hH).2
  set V := T.inverse.obj (T.inverse.obj S3w1_obj)
  set triM8 := rightMutationTriangle hH V
  have hTriM8 := rightMutationTriangle_distinguished hH V
  have hHV_mem : triangulatedSpan (fun Y => Y = T.inverse.obj S2w1_obj ∨ Y = Sw1_obj) triM8.obj₃ :=
    (hH.leftAdj.obj V).property
  exact Amut_orth0_rel ExtVanish O_obj Ttilde_obj Sw6_obj S2w6_obj S3w6_obj V
    (T.inverse.obj S2w1_obj) Sw1_obj M7 M8 hA0
    (fun _ h => extVanish_of_iso_left e7.symm h)
    (fun _ h => extVanish_of_iso_right e7.symm h)
    (hS3w6_orth_H _ (Or.inl rfl)) (hS3w6_orth_H _ (Or.inr rfl))
    (hM8_orth_H _ (le_triangulatedSpan _ _ (Or.inl rfl)))
    (hM8_orth_H _ (le_triangulatedSpan _ _ (Or.inr rfl)))
    (fun W hVW hH1 hH2 =>
      extVanish_first_left_of_distTriangle hTriM8 hVW
        (((triangulatedSpan_le_iff (T := leftOrthAllShifts W)).mpr (by
          rintro s (rfl | rfl) <;> assumption)) _ hHV_mem))

theorem Lmin_and_mutated_exceptional (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar)
    [T.functor.Linear k] [T.inverse.Linear k]
    (hH : LeftAdmissibleData (triangulatedSpan (fun Y =>
      Y = T.inverse.obj (pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1) ∨
      Y = pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1))) :
    let O_obj := pureCohObj (structureSheaf D.X.X) hCore.cohO
    let Ttilde_obj := pureCohObj D.tildeTangent hCore.cohTtilde
    let Sw1_obj := pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1
    let Sw6_obj := pureCohObj (D.S_bundle (1 • fundWeight 5) (isLP2Dominant_nsmul_omega6 1)) hCore.cohSw6
    let S2w1_obj := pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1
    let S2w6_obj := pureCohObj (D.S_bundle (2 • fundWeight 5) (isLP2Dominant_nsmul_omega6 2)) hCore.cohS2w6
    let S3w1_obj := pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1
    let S3w6_obj := pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6
    let A'0 : Fin 8 → BoundedCoherentDerived D.X.X :=
      ![ O_obj, Ttilde_obj, Sw6_obj, S2w6_obj, S3w6_obj,
         T.inverse.obj (T.inverse.obj S3w1_obj), T.inverse.obj S2w1_obj, Sw1_obj ]
    let B'0 : Fin 6 → BoundedCoherentDerived D.X.X :=
      ![ O_obj, Ttilde_obj, Sw6_obj, S2w6_obj, T.inverse.obj S2w1_obj, Sw1_obj ]
    let Lmin_dec : Fin 11 → ObjectProperty (BoundedCoherentDerived D.X.X) :=
      fun t => if t.1 < 3 then triangulatedSpan (fun Y => ∃ i : Fin 8, Y = A'0 i)
               else triangulatedSpan (fun Y => ∃ i : Fin 6, Y = B'0 i)
    let M7 := rightMutationObj hH S3w6_obj
    let M8 := rightMutationObj hH (T.inverse.obj (T.inverse.obj S3w1_obj))
    let A_mut : Fin 8 → BoundedCoherentDerived D.X.X :=
      ![ O_obj, Ttilde_obj, Sw6_obj, S2w6_obj, T.inverse.obj S2w1_obj, Sw1_obj, M7, M8 ]
    let supp : Fin 11 → ℕ := ![8, 8, 8, 6, 6, 6, 6, 6, 6, 6, 6]
    IsLefschetzDecomposition T Lmin_dec ∧
    Nonempty (M7 ≅ S3w6_obj) ∧
    IsPrefixTruncatedLefschetzCollection k T A_mut supp := by
  intro O_obj Ttilde_obj Sw1_obj Sw6_obj S2w1_obj S2w6_obj S3w1_obj S3w6_obj
    A'0 B'0 Lmin_dec M7 M8 A_mut supp
  have hDec := Lmin_isLefschetz D hCore T sigmaStar P hGeom
  have hM7 := (Amut_M7_iso D hCore T sigmaStar P hH).1
  have hAmut_exc0 := Amut_exc0 D hCore T sigmaStar P hGeom hH
  have hAmut_orth0 := Amut_orth0 D hCore T sigmaStar P hGeom hH
  set V := T.inverse.obj (T.inverse.obj S3w1_obj)
  set triM8 := rightMutationTriangle hH V
  have hTriM8 := rightMutationTriangle_distinguished hH V
  have hHV_mem : triangulatedSpan (fun Y => Y = T.inverse.obj S2w1_obj ∨ Y = Sw1_obj) triM8.obj₃ :=
    (hH.leftAdj.obj V).property
  have hL0 : Lmin_dec 0 = triangulatedSpan (fun Y => ∃ i : Fin 8, Y = A'0 i) := by simp [Lmin_dec]
  have hM8_mem_A0 : Lmin_dec 0 M8 := by
    rw [hL0]
    have hV_mem : triangulatedSpan (fun Y => ∃ i : Fin 8, Y = A'0 i) V := le_triangulatedSpan _ _ ⟨5, rfl⟩
    have hH_le_A0 : triangulatedSpan (fun Y => Y = T.inverse.obj S2w1_obj ∨ Y = Sw1_obj) ≤
        triangulatedSpan (fun Y => ∃ i : Fin 8, Y = A'0 i) :=
      (triangulatedSpan_le_iff (T := triangulatedSpan _)).mpr (by
        rintro s (rfl | rfl)
        · exact le_triangulatedSpan _ _ ⟨6, rfl⟩
        · exact le_triangulatedSpan _ _ ⟨7, rfl⟩)
    have hinv := inv_rot_of_distTriang triM8 hTriM8
    exact prop_of_distTriang triM8.invRotate hinv
      ((triangulatedSpan _).le_shift (-1) _ (hH_le_A0 _ hHV_mem)) hV_mem
  have hM7_mem_A0 : Lmin_dec 0 M7 := by
    rw [hL0]
    rcases hM7 with ⟨e7⟩
    exact (triangulatedSpan _).prop_of_iso e7.symm (le_triangulatedSpan _ _ ⟨4, rfl⟩)
  have hAmut_mem_Lmin : ∀ (t : Fin 11) (p : Fin 8), p.1 < supp t → Lmin_dec t (A_mut p) := by
    intro t p hp
    by_cases ht : t.1 < 3
    · simp only [Lmin_dec, ht, ↓reduceIte]
      have hm7 : triangulatedSpan (fun Y => ∃ i : Fin 8, Y = A'0 i) M7 := by rw [← hL0]; exact hM7_mem_A0
      have hm8 : triangulatedSpan (fun Y => ∃ i : Fin 8, Y = A'0 i) M8 := by rw [← hL0]; exact hM8_mem_A0
      exact Amut_mem_A0_rel (triangulatedSpan (fun Y => ∃ i : Fin 8, Y = A'0 i))
        O_obj Ttilde_obj Sw6_obj S2w6_obj S3w6_obj V (T.inverse.obj S2w1_obj) Sw1_obj M7 M8
        (fun i => le_triangulatedSpan _ _ ⟨i, rfl⟩) hm7 hm8 p
    · simp only [Lmin_dec, ht, ↓reduceIte]
      have hp6 : p.1 < 6 := by change p.1 < supp86 t at hp; rw [supp86_eq_if] at hp; simp [ht] at hp; exact hp
      have hEqB : A_mut p = B'0 ⟨p.1, hp6⟩ :=
        Amut_eq_B0_rel O_obj Ttilde_obj Sw6_obj S2w6_obj (T.inverse.obj S2w1_obj) Sw1_obj M7 M8 p hp6
      rw [hEqB]
      exact le_triangulatedSpan _ _ ⟨⟨p.1, hp6⟩, rfl⟩
  refine ⟨hDec, hM7, supp86_le_8, supp86_anti, ?_, ?_⟩
  · intro t p _
    simpa only [twistByInt_ofNat] using isExceptional_twistByInt D T (t.1 : ℤ) (hAmut_exc0 p)
  · intro t₁ t₂ p₁ p₂ hp₁ hp₂ hord n
    rcases hord with hlt | ⟨rfl, hplt⟩
    · have hm1 : Nat.iterate (twistProp T) t₁.1 (Lmin_dec t₁)
          (Nat.iterate T.functor.obj t₁.1 (A_mut p₁)) := by
        have hSpan : triangulatedSpan (Lmin_dec t₁) = Lmin_dec t₁ := by
          by_cases h1 : t₁.1 < 3 <;>
            simp only [Lmin_dec, h1, ↓reduceIte] <;>
            exact le_antisymm ((triangulatedSpan_le_iff (P := triangulatedSpan _)
              (T := triangulatedSpan _)).mpr le_rfl) (le_triangulatedSpan _)
        rw [← hSpan, iterate_twistProp_triangulatedSpan]
        exact le_triangulatedSpan _ _ ⟨A_mut p₁, hAmut_mem_Lmin t₁ p₁ hp₁, rfl⟩
      have hm2 : Nat.iterate (twistProp T) t₂.1 (Lmin_dec t₂)
          (Nat.iterate T.functor.obj t₂.1 (A_mut p₂)) := by
        have hSpan : triangulatedSpan (Lmin_dec t₂) = Lmin_dec t₂ := by
          by_cases h2 : t₂.1 < 3 <;>
            simp only [Lmin_dec, h2, ↓reduceIte] <;>
            exact le_antisymm ((triangulatedSpan_le_iff (P := triangulatedSpan _)
              (T := triangulatedSpan _)).mpr le_rfl) (le_triangulatedSpan _)
        rw [← hSpan, iterate_twistProp_triangulatedSpan]
        exact le_triangulatedSpan _ _ ⟨A_mut p₂, hAmut_mem_Lmin t₂ p₂ hp₂, rfl⟩
      exact hDec.2 t₁ t₂ hlt _ _ hm1 hm2 n
    · simpa only [twistByInt_ofNat] using extVanish_twistByInt D T (t₁.1 : ℤ) (hAmut_orth0 p₁ p₂ hplt) n

end E6Adjoint.Proofs.Section3
