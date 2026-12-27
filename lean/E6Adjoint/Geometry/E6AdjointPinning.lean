-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Foundations.TriangulatedCalculus
public import E6Adjoint.Derived.CayleyTransfer
public import E6Adjoint.Derived.AdjointMonad
public import E6Adjoint.Derived.ExteriorComplex
public import E6Adjoint.Derived.GradedLayers
public import E6Adjoint.Derived.KoszulTransfer
public import E6Adjoint.Derived.SliceResolution
public import E6Adjoint.Geometry.ConnectedSlice
public import E6Adjoint.MainStatements
public import E6Adjoint.Foundations.CoherentFree
public import E6Adjoint.Combinatorics.GeometryBridge
public import E6Adjoint.Combinatorics.Proofs.CriticalTwists

@[expose] public section

/-!
# Geometric Pinning of `E6AdjointObjects` & Printed External-Theorem Interfaces (explicit typed hypotheses)

## 1. Pure-Bundle Local-Freeness Bridges (Proved in Pure Mathlib `v4.37.1`)
- `isLocallyFreeOfRank_of_iso`
- `isPureVectorBundle_of_iso`
- `isPureVectorBundle_pureCohObj_of_locallyFree`
- `isPureVectorBundle_and_rank_of_iso_pureCohObj`

## 2. Canonical Derived-Category Indexing (`irredObj`, `namedObj`, `twistByInt_add_iso`)
Maps combinatorial `Obj` entries to genuine derived-category objects in `BoundedCoherentDerived D.X.X`.

## 3. Printed External Theorems & Explicit Geometric-Pinning Interface (`PrintedInputsThm11`)
Contains transparent `Prop`-only hypotheses factored into:
- **External printed theorems of others (explicit typed hypotheses):**
  - `[Bot57]` R. Bott (1957), Thm IV' (p. 228) & `[Wey03]` J. Weyman (2003), Cor 4.1.9 (p. 115):
    absolute & relative Borel–Bott–Weil and Levi `A₅` (`GL₆`) tensor/Koszul filtrations.
  - `[Har77, III.7]` / `[BK89]`: Serre duality `𝕊_X^{-1} = T^{11}[-21]` on smooth projective `X = E₆/P₂`.
  - `[BKS21]` Belmans–Kuznetsov–Smirnov (2023), Thm 3.1 (p. 19) & App. A.1 (p. 32): full 27-object
    Lefschetz collection on `E₆/P₁` and Cartan cubic `F₄`-orbit.
  - `[Smi26]` M. N. Smirnov, arXiv:2107.07814v4, Thm 1.1 (p. 2), Lem 4.8 & Prop 4.11:
    full 24-object collection on `F₄/P₁`, and skyscraper spanning.
  - `[Bon89]` A. I. Bondal (1989) & `[BK89]` Bondal–Kapranov (1989): admissibility of finite
    exceptional collections and full-SOD components. Section 4 proves the rotation and
    codimension-one transfer using admissibility of exceptional collections and Serre duality.
  - `[Gab72]` P. Gabriel (1972): generic indecomposable classification for any `D^b(A₂)` pair `(A, B)`.
- The paper-specific assumptions describe the contact sequence, adjoint
  evaluation maps, graded representations, exterior complexes, orbit
  embeddings, restrictions and individual tensor and pullback identifications.
  These are input data. See `WHAT_TO_READ.md` for the deductions and limits.
-/

noncomputable section

set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Pretriangulated
open E6Adjoint.Triangulated E6Adjoint.TriangulatedCalculus E6Adjoint.Bundles
open E6Adjoint.GroupScheme E6Adjoint.Geometry E6Adjoint.MainStatements
open E6Adjoint.Combinatorics

namespace E6Adjoint.Pinning

universe u

/-! ### 1. Proved Pure-Vector-Bundle & Local-Freeness Bridges -/

/-- Local freeness of rank `r` is preserved under isomorphism of `𝒪_X`-modules. -/
theorem isLocallyFreeOfRank_of_iso {X : Scheme.{u}} {M N : X.Modules} {r : ℕ}
    (e : M ≅ N) (hM : IsLocallyFreeOfRank M r) : IsLocallyFreeOfRank N r := by
  intro x
  obtain ⟨U, hxU, s, hbasis⟩ := hM x
  let eApp : ∀ W : X.Opens, M.val.obj (Opposite.op W) ≃ₗ[Γ(X, W)] N.val.obj (Opposite.op W) :=
    fun W => LinearEquiv.ofLinear (e.hom.val.app (Opposite.op W)).hom (e.inv.val.app (Opposite.op W)).hom
      (LinearMap.ext fun y =>
        congrArg (fun φ : N ⟶ N => (φ.val.app (Opposite.op W)) y) e.inv_hom_id)
      (LinearMap.ext fun y =>
        congrArg (fun φ : M ⟶ M => (φ.val.app (Opposite.op W)) y) e.hom_inv_id)
  refine ⟨U, hxU, fun i => eApp U (s i), fun V hVU => ?_⟩
  obtain ⟨b, hb⟩ := hbasis V hVU
  refine ⟨b.map (eApp V), fun i => ?_⟩
  simp only [Module.Basis.map_apply, hb i]
  exact congrArg (fun φ => φ (s i)) (e.hom.val.naturality (homOfLE hVU).op)

/-- `IsPureVectorBundle` is preserved under isomorphism in `BoundedCoherentDerived X`. -/
theorem isPureVectorBundle_of_iso {X : Scheme.{u}} {K L : BoundedCoherentDerived X}
    (e : K ≅ L) (hK : IsPureVectorBundle X K) : IsPureVectorBundle X L := by
  let := schemeHasDerivedCategory X
  refine ⟨fun i hi => ?_, ?_⟩
  · have hIso : (DerivedCategory.homologyFunctor X.Modules i).obj K.obj ≅
        (DerivedCategory.homologyFunctor X.Modules i).obj L.obj :=
      (DerivedCategory.homologyFunctor X.Modules i).mapIso ((isBoundedCoherent X).ι.mapIso e)
    exact IsZero.of_iso (hK.1 i hi) hIso.symm
  · obtain ⟨r, hr⟩ := hK.2
    have hIso : (DerivedCategory.homologyFunctor X.Modules 0).obj K.obj ≅
        (DerivedCategory.homologyFunctor X.Modules 0).obj L.obj :=
      (DerivedCategory.homologyFunctor X.Modules 0).mapIso ((isBoundedCoherent X).ι.mapIso e)
    exact ⟨r, isLocallyFreeOfRank_of_iso hIso hr⟩

/-- Any locally free coherent sheaf `M` of rank `r` embeds via `pureCohObj` as a genuine
`IsPureVectorBundle` whose `H^0` is `IsLocallyFreeOfRank _ r`. -/
theorem isPureVectorBundle_pureCohObj_of_locallyFree {X : Scheme.{u}}
    (M : X.Modules) (hCoh : IsCoherent M) {r : ℕ} (hLF : IsLocallyFreeOfRank M r) :
    IsPureVectorBundle X (pureCohObj M hCoh) ∧
    IsLocallyFreeOfRank
      (letI := schemeHasDerivedCategory X
       (DerivedCategory.homologyFunctor X.Modules 0).obj (pureCohObj M hCoh).obj) r := by
  let := schemeHasDerivedCategory X
  have hIso0 : M ≅ (DerivedCategory.homologyFunctor X.Modules 0).obj (pureCohObj M hCoh).obj :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules 0).app M).symm
  have hLF0 : IsLocallyFreeOfRank
      ((DerivedCategory.homologyFunctor X.Modules 0).obj (pureCohObj M hCoh).obj) r :=
    isLocallyFreeOfRank_of_iso hIso0 hLF
  refine ⟨⟨fun i hi => ?_, ⟨r, hLF0⟩⟩, hLF0⟩
  exact E6Adjoint.Derived.isZero_homologyFunctor_singleFunctor M i hi

/-- If `K ≅ pureCohObj M hCoh` in `BoundedCoherentDerived X` and `M` is locally free of rank `r`,
then `K` is a pure vector bundle with `IsLocallyFreeOfRank (H^0 K) r`. -/
theorem isPureVectorBundle_and_rank_of_iso_pureCohObj {X : Scheme.{u}}
    {K : BoundedCoherentDerived X} {M : X.Modules} {hCoh : IsCoherent M} {r : ℕ}
    (e : K ≅ pureCohObj M hCoh) (hLF : IsLocallyFreeOfRank M r) :
    IsPureVectorBundle X K ∧
    IsLocallyFreeOfRank
      (letI := schemeHasDerivedCategory X
       (DerivedCategory.homologyFunctor X.Modules 0).obj K.obj) r := by
  let := schemeHasDerivedCategory X
  have hP := isPureVectorBundle_pureCohObj_of_locallyFree M hCoh hLF
  have hIso0 : (DerivedCategory.homologyFunctor X.Modules 0).obj (pureCohObj M hCoh).obj ≅
      (DerivedCategory.homologyFunctor X.Modules 0).obj K.obj :=
    (DerivedCategory.homologyFunctor X.Modules 0).mapIso
      ((isBoundedCoherent X).ι.mapIso e.symm)
  exact ⟨isPureVectorBundle_of_iso e.symm hP.1, isLocallyFreeOfRank_of_iso hIso0 hP.2⟩

/-- Explicit `L_{P₂}`-dominance constructor for `mk a₁ a₂ a₃ a₄ a₅ a₆` (works for arbitrary `a₂ : ℤ`). -/
lemma isLP2Dominant_mk (a₁ a₂ a₃ a₄ a₅ a₆ : ℤ)
    (h1 : 0 ≤ a₁) (h3 : 0 ≤ a₃) (h4 : 0 ≤ a₄) (h5 : 0 ≤ a₅) (h6 : 0 ≤ a₆) :
    IsLP2Dominant (mk a₁ a₂ a₃ a₄ a₅ a₆) :=
  ⟨h1, h3, h4, h5, h6⟩

/-! ### 2. Canonical Derived-Category Bundle Indexing on `X = E₆/P₂` -/

section Setup

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
variable (D : E6AdjointObjects k)
variable [HasZeroObject (BoundedCoherentDerived D.X.X)]
  [HasShift (BoundedCoherentDerived D.X.X) ℤ]
  [Preadditive (BoundedCoherentDerived D.X.X)]
  [∀ n : ℤ, (shiftFunctor (BoundedCoherentDerived D.X.X) n).Additive]
  [Pretriangulated (BoundedCoherentDerived D.X.X)]
  [Linear k (BoundedCoherentDerived D.X.X)]

/-- Exact `D^b(X)` object corresponding to any `L_{P₂}`-dominant weight `lam`, given coherence
of all finite-rank homogeneous vector bundles `D.S_bundle lam hlam` on the Noetherian smooth
projective variety `X = E₆/P₂`. -/
def irredObj (hCohAll : ∀ lam : E6Weight, (hlam : IsLP2Dominant lam) →
    IsCoherent (D.S_bundle lam hlam)) (lam : E6Weight) (hlam : IsLP2Dominant lam) :
    BoundedCoherentDerived D.X.X :=
  pureCohObj (D.S_bundle lam hlam) (hCohAll lam hlam)

/-- Helper: `pureCohObj` is independent of the proof of `IsCoherent` (proof irrelevance). -/
lemma pureCohObj_eq_of_eq {X : Scheme.{u}} {M N : X.Modules} (h : M = N)
    (hM : IsCoherent M) (hN : IsCoherent N) :
    pureCohObj M hM = pureCohObj N hN := by
  subst h; rfl

/-- Exact `D^b(X)` object corresponding to a named collection entry `(kind, t) : Obj`. -/
def namedObj (hCore : CoreBundleCoherence D)
    (hCohAll : ∀ lam : E6Weight, (hlam : IsLP2Dominant lam) → IsCoherent (D.S_bundle lam hlam))
    (T : BoundedCoherentDerived D.X.X ≌ BoundedCoherentDerived D.X.X) :
    Obj → BoundedCoherentDerived D.X.X
  | (.O, t) => twistByInt D T t (pureCohObj (structureSheaf D.X.X) hCore.cohO)
  | (.T, t) => twistByInt D T t (pureCohObj D.tildeTangent hCore.cohTtilde)
  | (.S1 a, t) => twistByInt D T t (irredObj D hCohAll (a • fundWeight 0) (isLP2Dominant_nsmul_omega1 a))
  | (.S6 a, t) => twistByInt D T t (irredObj D hCohAll (a • fundWeight 5) (isLP2Dominant_nsmul_omega6 a))

/-- Iterated twist compatibility: `twistByInt D T (n : ℤ) M = Nat.iterate T.functor.obj n M`. -/
lemma twistByInt_ofNat (T : BoundedCoherentDerived D.X.X ≌ BoundedCoherentDerived D.X.X)
    (n : ℕ) (M : BoundedCoherentDerived D.X.X) :
    twistByInt D T (n : ℤ) M = Nat.iterate T.functor.obj n M := by
  simp [twistByInt]

lemma twistByInt_zero (T : BoundedCoherentDerived D.X.X ≌ BoundedCoherentDerived D.X.X)
    (M : BoundedCoherentDerived D.X.X) :
    twistByInt D T 0 M = M := by
  simp [twistByInt]

lemma twistByInt_neg_one (T : BoundedCoherentDerived D.X.X ≌ BoundedCoherentDerived D.X.X)
    (M : BoundedCoherentDerived D.X.X) :
    twistByInt D T (-1) M = T.inverse.obj M := by
  simp [twistByInt]

lemma twistByInt_neg_two (T : BoundedCoherentDerived D.X.X ≌ BoundedCoherentDerived D.X.X)
    (M : BoundedCoherentDerived D.X.X) :
    twistByInt D T (-2) M = T.inverse.obj (T.inverse.obj M) := by
  simp [twistByInt]

/-- Helper: apply an endofunctor `F` `m` times to an isomorphism. -/
def iterMapIso {𝒞 : Type*} [Category 𝒞] (F : 𝒞 ⥤ 𝒞) : ∀ (m : ℕ) {A B : 𝒞},
    (A ≅ B) → (Nat.iterate F.obj m A ≅ Nat.iterate F.obj m B)
  | 0, _, _, e => e
  | m + 1, _, _, e => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact F.mapIso (iterMapIso F m e)

/-- Twist additivity `twistByInt D T s (twistByInt D T t M) ≅ twistByInt D T (s + t) M` for
any equivalence `T`. -/
def twistByInt_add_iso (T : BoundedCoherentDerived D.X.X ≌ BoundedCoherentDerived D.X.X)
    (s t : ℤ) (M : BoundedCoherentDerived D.X.X) :
    twistByInt D T s (twistByInt D T t M) ≅ twistByInt D T (s + t) M := by
  have hcancelL : ∀ (a b : ℕ) (X : BoundedCoherentDerived D.X.X),
      Nat.iterate T.functor.obj a (Nat.iterate T.inverse.obj b X) ≅
        twistByInt D T ((a : ℤ) - (b : ℤ)) X := by
    intro a
    induction a with
    | zero =>
      intro b X
      simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_sub]
      cases b with
      | zero => simp only [Function.iterate_zero, id_eq, Nat.cast_zero, neg_zero, twistByInt_zero]; exact Iso.refl _
      | succ b =>
        have hlt : ¬ (0 : ℤ) ≤ -((b + 1 : ℕ) : ℤ) := by omega
        simp only [twistByInt, hlt, ↓reduceIte, neg_neg, Int.toNat_natCast]
        exact Iso.refl _
    | succ a iha =>
      intro b X
      cases b with
      | zero =>
        simp only [Function.iterate_zero, id_eq, Nat.cast_zero, sub_zero, twistByInt_ofNat]
        exact Iso.refl _
      | succ b =>
        have hstep : Nat.iterate T.functor.obj (a + 1) (Nat.iterate T.inverse.obj (b + 1) X) ≅
            Nat.iterate T.functor.obj a (Nat.iterate T.inverse.obj b X) := by
          have h1 : Nat.iterate T.functor.obj (a + 1) (Nat.iterate T.inverse.obj (b + 1) X) =
              Nat.iterate T.functor.obj a (T.functor.obj (T.inverse.obj (Nat.iterate T.inverse.obj b X))) := by
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
          rw [h1]
          exact iterMapIso T.functor a (T.counitIso.app _)
        have hsub : ((a + 1 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := by omega
        rw [hsub]
        exact hstep ≪≫ iha b X
  have hcancelR : ∀ (a b : ℕ) (X : BoundedCoherentDerived D.X.X),
      Nat.iterate T.inverse.obj a (Nat.iterate T.functor.obj b X) ≅
        twistByInt D T ((b : ℤ) - (a : ℤ)) X := by
    intro a
    induction a with
    | zero =>
      intro b X
      simp only [Function.iterate_zero, id_eq, Nat.cast_zero, sub_zero, twistByInt_ofNat]
      exact Iso.refl _
    | succ a iha =>
      intro b X
      cases b with
      | zero =>
        simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_sub]
        have hlt : ¬ (0 : ℤ) ≤ -((a + 1 : ℕ) : ℤ) := by omega
        simp only [twistByInt, hlt, ↓reduceIte, neg_neg, Int.toNat_natCast]
        exact Iso.refl _
      | succ b =>
        have hstep : Nat.iterate T.inverse.obj (a + 1) (Nat.iterate T.functor.obj (b + 1) X) ≅
            Nat.iterate T.inverse.obj a (Nat.iterate T.functor.obj b X) := by
          have h1 : Nat.iterate T.inverse.obj (a + 1) (Nat.iterate T.functor.obj (b + 1) X) =
              Nat.iterate T.inverse.obj a (T.inverse.obj (T.functor.obj (Nat.iterate T.functor.obj b X))) := by
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
          rw [h1]
          exact iterMapIso T.inverse a (T.unitIso.app _).symm
        have hsub : ((b + 1 : ℕ) : ℤ) - ((a + 1 : ℕ) : ℤ) = (b : ℤ) - (a : ℤ) := by omega
        rw [hsub]
        exact hstep ≪≫ iha b X
  by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t
  · simp only [twistByInt, hs, ht, ↓reduceIte]
    have hst : 0 ≤ s + t := by omega
    simp only [hst, ↓reduceIte, ← Function.iterate_add_apply]
    have heq : s.toNat + t.toNat = (s + t).toNat := by omega
    exact eqToIso (by rw [heq])
  · simp only [twistByInt, hs, ht, ↓reduceIte]
    have heq : (s.toNat : ℤ) - ((-t).toNat : ℤ) = s + t := by omega
    rw [← heq]; exact hcancelL s.toNat (-t).toNat M
  · simp only [twistByInt, hs, ht, ↓reduceIte]
    have heq : (t.toNat : ℤ) - ((-s).toNat : ℤ) = s + t := by omega
    rw [← heq]; exact hcancelR (-s).toNat t.toNat M
  · simp only [twistByInt, hs, ht, ↓reduceIte]
    have hst : ¬ 0 ≤ s + t := by omega
    simp only [hst, ↓reduceIte, ← Function.iterate_add_apply]
    have heq : (-s).toNat + (-t).toNat = (-(s + t)).toNat := by omega
    exact eqToIso (by rw [heq])

/-- **Generic `[Gab72]` / `[Bon89]` Gabriel Indecomposable Classification for `D^b(A₂)`:**
In any `k`-linear triangulated category `𝒞`, for any 2-object exceptional collection `(A, B)` with
`Ext^•(B, A) = 0` and `Ext^•(A, B) = k[-d]` (1-dimensional in degree `d`), with `C` completing a
nonzero morphism `A ⟶ B⟦d⟧` to a distinguished triangle `A ⟶ B⟦d⟧ ⟶ C ⟶ A[1]`:
1. Every nonzero object `W ∈ ⟨A, B⟩` has a retract isomorphic to a shift of `A`, `B`, or `C`.
2. Every exceptional (hence indecomposable) object `Z ∈ ⟨A, B⟩` is itself isomorphic to a shift
   of `A`, `B`, or `C`. -/
def GabrielA2Property (k : Type u) [Field k] (𝒞 : Type*) [Category 𝒞]
    [HasZeroObject 𝒞] [HasShift 𝒞 ℤ] [Preadditive 𝒞]
    [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞] [Linear k 𝒞] : Prop :=
  ∀ (A B : 𝒞) (d : ℤ),
    IsExceptional k A → IsExceptional k B → ExtVanish B A →
    Nonempty ((A ⟶ B⟦d⟧) ≃ₗ[k] k) →
    (∀ p : ℤ, p ≠ d → Subsingleton (A ⟶ B⟦p⟧)) →
    ∀ (tri : Triangle 𝒞), tri ∈ distTriang 𝒞 →
      tri.obj₁ = A → tri.obj₂ = B⟦d⟧ → tri.mor₁ ≠ 0 →
      (∀ W : 𝒞, triangulatedSpan (fun Y => Y = A ∨ Y = B) W → ¬ IsZero W →
        ∃ (U : 𝒞) (s : U ⟶ W) (r : W ⟶ U), s ≫ r = 𝟙 U ∧
          ∃ n : ℤ, Nonempty (U ≅ A⟦n⟧) ∨ Nonempty (U ≅ B⟦n⟧) ∨ Nonempty (U ≅ tri.obj₃⟦n⟧)) ∧
      (∀ Z : 𝒞, triangulatedSpan (fun Y => Y = A ∨ Y = B) Z → IsExceptional k Z →
        ∃ n : ℤ, Nonempty (Z ≅ A⟦n⟧) ∨ Nonempty (Z ≅ B⟦n⟧) ∨ Nonempty (Z ≅ tri.obj₃⟦n⟧))

/-- Coherence of the structure sheaf and the local bases suffice. -/
theorem bundleCoherence (hCore : CoreBundleCoherence D)
    (lam : E6Weight) (hlam : IsLP2Dominant lam) : IsCoherent (D.S_bundle lam hlam) :=
  isCoherent_of_isLocallyFreeOfRank hCore.cohO (D.S_bundle_locallyFree lam hlam)

/-- A complex of sheaves for an exterior power with its unshifted term
labels and degree-zero cohomology labels. Only dominant labels are used. -/
def ExteriorPresentation (hCore : CoreBundleCoherence D) (n : ℕ) (terms coh : List Wt) : Prop :=
  letI := schemeHasDerivedCategory D.X.X
  ∃ S : Wt → BoundedCoherentDerived D.X.X,
    (∀ w (hw : IsLP2Dominant w), S w = irredObj D (bundleCoherence D hCore) w hw) ∧
    (∀ w ∈ terms ++ coh, IsLP2Dominant w) ∧
    ExteriorComplex.Model (isBoundedCoherent D.X.X).ι S n terms coh

/-- A point in the open Cartan cubic complement. -/
def RegularSection (k : Type u) [Field k] := {s : Fin 27 → k // cartanCubicEval s ≠ 0}

theorem regularSection_nonempty : Nonempty (RegularSection k) :=
  ⟨⟨s0Vec k, by rw [cartanCubic_s0Vec]; exact one_ne_zero⟩⟩

/-- The sheaf dual to the bundle of sections used to cut out a slice. -/
abbrev SliceDual := D.S_bundle (mk 0 (-1) 0 0 0 1)
  (isLP2Dominant_mk 0 (-1) 0 0 0 1 (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Geometric input for the slice. The orbit is assumed open and closed.
Its surjectivity is a consequence of the Koszul calculation. -/
structure SliceGeometry (hCore : CoreBundleCoherence D)
    (cosec : SliceDual D ⟶ structureSheaf D.X.X) (Z : BoundedCoherentDerived D.X.X) where
  Y : Scheme.{u}
  inclusion : Y ⟶ D.X.X
  zero_locus : IsZeroLocusOfCosection inclusion cosec
  orbit : D.f4Adj.X ⟶ Y
  occupied : Nonempty D.f4Adj.X
  orbit_open : IsOpenImmersion orbit
  orbit_closed : IsClosed (Set.range orbit)
  push_coherent : IsCoherent ((Scheme.Modules.pushforward inclusion).obj (structureSheaf Y))
  push_unit : Nonempty (pureCohObj ((Scheme.Modules.pushforward inclusion).obj (structureSheaf Y))
    push_coherent ≅ Z)
  base : Algebra k Γ(Y, ⊤)
  sections :
    letI := base
    Nonempty (Γ(Y, ⊤) ≃ₗ[k] (pureCohObj (structureSheaf D.X.X) hCore.cohO ⟶
      pureCohObj ((Scheme.Modules.pushforward inclusion).obj (structureSheaf Y)) push_coherent))

/-- A Koszul complex with the seven prescribed exterior terms. -/
def SliceComplex (Λ : Fin 7 → BoundedCoherentDerived D.X.X)
    (Z : BoundedCoherentDerived D.X.X) : Prop :=
  letI := schemeHasDerivedCategory D.X.X
  SliceResolution.Resolved (isBoundedCoherent D.X.X).ι Λ Z

/-! ### 3. Geometric Pinning and External-Theorem Interfaces -/

/-- **Theorem 1.1 External Printed Theorems and Geometric-Pinning Interface (`PrintedInputsThm11`)**
for Theorem 1.1 of the paper.
- **Cited external printed theorems:** `[Bot57, Thm IV' p. 228]`, `[Wey03, Cor 4.1.9 p. 115, §5.1]`,
  `[Har77, III.7]`, `[BK89]`, `[Bon89]`, `[Gab72]`, `[BKS21, Thm 3.1 & App A.1]`, `[Smi26, Thm 1.1, Lem 3.2(4), Lem 4.8, Prop 4.11]`.
- **Geometric hypotheses.** The contact sequence and the weight-zero action are
  specified on sheaves and representations. `adjoint_evaluation`, `filt_Vn`,
  `monad_L2_complex` and `monad_end_complex` concern the monads and their
  individual terms. The two transfer inputs specify the objects, exact functors,
  geometric identifications, resolutions and external generation results.
- The conditional proofs, including the critical twists of Lemma 3.3 and
  the 352-row induction, are in Sections 3 and 4.
  No simultaneous geometric realization of all these fields is asserted. -/
structure PrintedInputsThm11
    [PreservesFiniteLimits (Scheme.Modules.pullback D.sigmaIso.hom)]
    (hCore : CoreBundleCoherence D)
    (T sigmaStar : BoundedCoherentDerived D.X.X ≌ BoundedCoherentDerived D.X.X)
    [T.functor.Additive] [T.functor.CommShift ℤ] [T.functor.IsTriangulated]
    [T.inverse.Additive] [T.inverse.CommShift ℤ] [T.inverse.IsTriangulated]
    [sigmaStar.functor.Additive] [sigmaStar.functor.CommShift ℤ] [sigmaStar.functor.IsTriangulated]
    [sigmaStar.inverse.Additive] [sigmaStar.inverse.CommShift ℤ] [sigmaStar.inverse.IsTriangulated] :
    Prop where
  /-- Pin the weight-zero representation before passing to the associated bundle. -/
  zero_weight_trivial : (D.irredP2Rep (mk 0 0 0 0 0 0)
    (isLP2Dominant_mk 0 0 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega))).mat = 1
  /-- Compatibility of the diagram involution with the hyperplane twist. -/
  sigma_comm_T : ∀ X : BoundedCoherentDerived D.X.X,
    Nonempty (sigmaStar.functor.obj (T.functor.obj X) ≅ T.functor.obj (sigmaStar.functor.obj X))
  /-- The ambient category has the induced triangulated structure. -/
  exact_inclusion :
    letI := schemeHasDerivedCategory D.X.X
    let F := (isBoundedCoherent D.X.X).ι
    ∃ (_ : F.Additive) (_ : F.CommShift ℤ), F.IsTriangulated
  /-- The contact sequence at twist zero, on sheaves. The other short
  exact sequence is already in `CoreBundleCoherence.contactExt`. -/
  contact_sequence :
    IsCoherent D.tangentBundle ∧
    ∃ (i : D.S_bundle (mk 0 (-1) 0 1 0 0)
        (isLP2Dominant_mk 0 (-1) 0 1 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)) ⟶
        D.tangentBundle)
      (p : D.tangentBundle ⟶ D.S_bundle (mk 0 1 0 0 0 0)
        (isLP2Dominant_mk 0 1 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)))
      (hz : i ≫ p = 0), (ShortComplex.mk i p hz).ShortExact
  /-- **`[Har77, III.7]` / `[BK89]` Serre duality on smooth projective `X = E₆/P₂`
  (`dim X = 21`, `ω_X ≅ 𝒪_X(-11)`, so `𝕊_X^{-1} = T^{11}[-21]`):**
  for all `A, B ∈ D^b(X)`, a `k`-linear duality `(T^{11} A[-21] ⟶ B) ≃ₗ[k] (B ⟶ A)*` natural in `B`. -/
  serre_X_inv_duality :
    ∃ (e : ∀ A B : BoundedCoherentDerived D.X.X,
      (Nat.iterate T.functor.obj 11 A⟦(-21 : ℤ)⟧ ⟶ B) ≃ₗ[k] Module.Dual k (B ⟶ A)),
      ∀ {A B B' : BoundedCoherentDerived D.X.X} (v : B ⟶ B')
        (f : Nat.iterate T.functor.obj 11 A⟦(-21 : ℤ)⟧ ⟶ B) (g : B' ⟶ A),
        e A B' (f ≫ v) g = e A B f (v ≫ g)
  /-- **`[Bot57, Thm IV' p. 228]` / `[Wey03, Cor 4.1.9 p. 115]` Absolute Borel–Bott–Weil &
  Levi `A₅` (`GL₆`) tensor-product decomposition on `X = E₆/P₂`:** -/
  bbw_irr_ext_vanish : ∀ X_obj Y_obj : Obj,
    extIrr X_obj Y_obj = some [] →
    ExtVanish (namedObj D hCore (bundleCoherence D hCore) T X_obj) (namedObj D hCore (bundleCoherence D hCore) T Y_obj)
  bbw_irr_single_trivial_ext : ∀ (X_obj Y_obj : Obj) (d : ℕ),
    extIrr X_obj Y_obj = some [(d, mk 0 0 0 0 0 0)] →
    Nonempty ((namedObj D hCore (bundleCoherence D hCore) T X_obj ⟶ (namedObj D hCore (bundleCoherence D hCore) T Y_obj)⟦(d : ℤ)⟧) ≃ₗ[k] k) ∧
    ∀ p : ℤ, p ≠ (d : ℤ) → Subsingleton (namedObj D hCore (bundleCoherence D hCore) T X_obj ⟶ (namedObj D hCore (bundleCoherence D hCore) T Y_obj)⟦p⟧)
  /-- Absolute BBW with the minuscule tensor rule. If the complete product
  is acyclic, each of its direct summands is acyclic as well. -/
  bbw_pair_vanish : ∀ (lam mu : E6Weight) (hlam : IsLP2Dominant lam) (hmu : IsLP2Dominant mu)
    (summands : List Wt),
    TensorCover (dualL lam) mu summands →
    extProfile summands = some [] →
    ExtVanish (irredObj D (bundleCoherence D hCore) lam hlam) (irredObj D (bundleCoherence D hCore) mu hmu)
  bbw_single_trivial_ext : ∀ (lam mu : E6Weight) (hlam : IsLP2Dominant lam) (hmu : IsLP2Dominant mu)
    (summands : List Wt) (d : ℕ),
    SingleTensor (dualL lam) mu summands →
    extProfile summands = some [(d, mk 0 0 0 0 0 0)] →
    Nonempty ((irredObj D (bundleCoherence D hCore) lam hlam ⟶ (irredObj D (bundleCoherence D hCore) mu hmu)⟦(d : ℤ)⟧) ≃ₗ[k] k) ∧
    ∀ p : ℤ, p ≠ (d : ℤ) → Subsingleton (irredObj D (bundleCoherence D hCore) lam hlam ⟶ (irredObj D (bundleCoherence D hCore) mu hmu)⟦p⟧)
  /-- Evaluation and dual evaluation on the two summands of the adjoint
  representation plus the trivial line. The input specifies the two nonzero
  composites in a common one-dimensional subspace and the Levi identification of middle
  cohomology. The scalar, monad, exact sequences and twists are derived. -/
  adjoint_evaluation :
    let O := structureSheaf D.X.X
    let H := D.S_bundle (mk 1 (-1) 0 0 0 1)
      (isLP2Dominant_mk 1 (-1) 0 0 0 1 (by omega) (by omega) (by omega) (by omega) (by omega))
    ∃ (_ : Linear k D.X.X.Modules) (A U : D.X.X.Modules)
      (hA : IsCoherent A) (hW : IsCoherent (U ⊞ O)),
      Nonempty (pureCohObj A hA ≅ namedObj D hCore (bundleCoherence D hCore) T (.T, -1)) ∧
      Nonempty (pureCohObj (U ⊞ O) hW ≅
        E6Adjoint.KoszulTransfer.directSum (List.replicate 79 (pureCohObj O hCore.cohO))) ∧
      AdjointMonad.Evaluation k A U O D.tildeTangent H
  /-- The graded pieces of the three representations. Within a layer the
  Levi summands split. The actual order of the layers is kept in the filtration,
  independently of the enumeration used for the weight checks. For the adjoint
  we only need the list of individual constituents, in some filtration order.
  The middle-layer argument for M₁ and M₆ is a consequence of this same input. -/
  filt_Vn : ∀ (n : ℕ) (μ : E6Weight) (hμ : IsLP2Dominant μ),
    (n = 1 ∨ n = 6 ∨ n = 2) →
    let layers := if n = 1 ∨ n = 6 then (grV n).map (tensorMinuscule μ)
      else (grV2Pieces μ).map (fun w => [w])
    ∃ (Vμ : BoundedCoherentDerived D.X.X) (S : Wt → BoundedCoherentDerived D.X.X),
      (∀ w (hw : IsLP2Dominant w), S w = irredObj D (bundleCoherence D hCore) w hw) ∧
      (∀ w ∈ layers.flatten, IsLP2Dominant w) ∧
      HasFiniteFiltration Vμ (List.replicate (if n = 2 then 78 else 27) (irredObj D (bundleCoherence D hCore) μ hμ)) ∧
      HasGradedLayers S Vμ layers
  /-- Exterior square of M₁ or M₆ with coefficients. The input specifies
  the sheaf complex, the multiset of summands in its terms and its derived
  value. Its Postnikov tower and all retractions are proved. -/
  monad_L2_complex : ∀ (n : ℕ) (μ : E6Weight), IsLP2Dominant μ →
    (n = 1 ∨ n = 6) →
    let terms := if n = 1 then lam2M1TermsWithMult μ else (lam2M1TermsWithMult (sigma μ)).map sigma
    let coh := if n = 1 then lam2M1Coh μ else (lam2M1Coh (sigma μ)).map sigma
    ExteriorPresentation D hCore 2 terms coh
  /-- The last two entries of the multiplicity table are the two
  cohomology summands in Proposition 2.2. The preceding entries are
  the terms of the complex, with their binomial multiplicities. -/
  monad_end_complex : ∀ (r n : ℕ) (t : ℤ),
    (r = 3 ∨ r = 4) → (n = 1 ∨ n = 6) →
    ∃ terms coh : List Wt, terms ++ coh = monadEndPiecesWithMult r n t ∧
      coh.length = 2 ∧ ExteriorPresentation D hCore r terms coh
  /-- [BKS21, Thm 3.1] generation, the Levi filtration of the pullback on the
  correspondence, and relative BBW [Bot57, Wey03] on each individual branch.
  The two functors are exact. Proposition 4.2 derives the image filtration. -/
  cayley_bks21_fm : ∀ p : ℕ, (p = 1 ∨ p = 6) →
    E6Adjoint.CayleyTransfer.Inputs.{u} p IsLP2Dominant (irredObj D (bundleCoherence D hCore))
  /-- **`[BKS21, App A.1]` + `[Smi26, Thm 1.1, Lem 4.8 & Prop 4.11]` + Koszul resolutions on
  smooth zero loci `Y_s = Z(s) ≅ F₄/P₁`:**
  (Proposition 4.1(3) is PROVED from this in `Section4_Fullness.lean`!) -/
  f4_smirnov_koszul_data :
    let Idx := RegularSection k
    ∃ (𝒞s : Idx → Type u)
      (_ : ∀ s, Category.{u, u} (𝒞s s))
      (_ : ∀ s, HasZeroObject (𝒞s s))
      (_ : ∀ s, HasShift (𝒞s s) ℤ)
      (_ : ∀ s, Preadditive (𝒞s s))
      (_ : ∀ s (n : ℤ), (shiftFunctor (𝒞s s) n).Additive)
      (_ : ∀ s, Pretriangulated (𝒞s s))
      (iPush : ∀ s, 𝒞s s ⥤ BoundedCoherentDerived D.X.X)
      (_ : ∀ s, (iPush s).Additive)
      (_ : ∀ s, (iPush s).CommShift ℤ)
      (_ : ∀ s, (iPush s).IsTriangulated)
      (OY UY TtildeY TtildeX_res : ∀ s, ℕ → 𝒞s s)
      (dual : (Fin 27 → k) →+ (SliceDual D ⟶ structureSheaf D.X.X))
      (slice : ∀ s : Idx, SliceGeometry D hCore (dual s.val) ((iPush s).obj (OY s 0))),
      -- [Smi26, Thm 1.1]: the 24 bundles `(𝒪_Y(t), 𝒰_Y(t), T̃_Y(t))` (`3 ≤ t ≤ 10`) generate `D^b(Y_s)`
      (∀ s, IsIso (slice s).orbit → ∀ E : 𝒞s s, triangulatedSpan (fun Z =>
        ∃ t : ℕ, 3 ≤ t ∧ t ≤ 10 ∧ (Z = OY s t ∨ Z = UY s t ∨ Z = TtildeY s t)) E) ∧
      -- Closed-point coverage and the skyscraper test for vanishing.
      -- The right-orthogonal conclusion follows using Serre duality in §4.
      (∃ (sky : {x : D.X.X // IsClosed ({x} : Set D.X.X)} → BoundedCoherentDerived D.X.X),
        (∀ x : {x : D.X.X // IsClosed ({x} : Set D.X.X)},
          ∃ s : Idx, x.val ∈ Set.range (slice s).inclusion) ∧
        (∀ (x : {x : D.X.X // IsClosed ({x} : Set D.X.X)}) (s : Idx), x.val ∈ Set.range (slice s).inclusion →
          ∃ E : 𝒞s s, Nonempty ((iPush s).obj E ≅ sky x)) ∧
        (∀ Z : BoundedCoherentDerived D.X.X, (∀ x, ExtVanish Z (sky x)) → IsZero Z)) ∧
      -- One resolution per slice, tensor products and projection formulas.
      E6Adjoint.KoszulTransfer.Inputs (SliceComplex D) (irredObj D (bundleCoherence D hCore))
        (fun r => namedObj D hCore (bundleCoherence D hCore) T (.O, r))
        (fun r => namedObj D hCore (bundleCoherence D hCore) T (.S1 1, r))
        (fun r => namedObj D hCore (bundleCoherence D hCore) T (.T, r))
        (fun s t => (iPush s).obj (OY s t))
        (fun s t => (iPush s).obj (UY s t))
        (fun s t => (iPush s).obj (TtildeX_res s t)) ∧
      (∀ s (t : ℕ), 3 ≤ t → t ≤ 10 →
        ∃ tri : Triangle (𝒞s s), tri ∈ distTriang (𝒞s s) ∧
          tri.obj₁ = TtildeY s t ∧ tri.obj₂ = TtildeX_res s t ∧ tri.obj₃ = UY s t)
  /-- **`[Bon89]` / `[BK89]` Admissibility of finite exceptional collections and full SOD
  components.** Section 4 deduces rotation and the deletion argument from these inputs
  and Serre duality. -/
  bondal_rightAdmissible_of_exceptional : ∀ {n : ℕ} (E : Fin n → BoundedCoherentDerived D.X.X),
    IsExceptionalCollection k E →
    Nonempty (RightAdmissibleData (triangulatedSpan (fun Y => ∃ i : Fin n, Y = E i)))
  bondal_sod_component_rightAdmissible : ∀ {m : ℕ} (hm : 0 < m)
    (D_dec : Fin m → ObjectProperty (BoundedCoherentDerived D.X.X))
    [(D_dec ⟨0, hm⟩).IsTriangulated] [(D_dec ⟨0, hm⟩).IsClosedUnderIsomorphisms],
    IsFullLefschetzDecomposition T D_dec →
    (∀ i : Fin m, (D_dec i).IsTriangulated ∧ (D_dec i).IsClosedUnderIsomorphisms) →
    Nonempty (RightAdmissibleData (D_dec ⟨0, hm⟩))
  /-- **Generic `[Gab72]` / `[Bon89]` Gabriel's Theorem for `D^b(A₂)` on `D^b(X)`:** -/
  gabriel_A2_X : GabrielA2Property k (BoundedCoherentDerived D.X.X)

/-- Coherence of each homogeneous bundle is independent of the other inputs. -/
theorem PrintedInputsThm11.cohAll {D : E6AdjointObjects k}
    [HasZeroObject (BoundedCoherentDerived D.X.X)]
    [HasShift (BoundedCoherentDerived D.X.X) ℤ]
    [Preadditive (BoundedCoherentDerived D.X.X)]
    [∀ n : ℤ, (shiftFunctor (BoundedCoherentDerived D.X.X) n).Additive]
    [Pretriangulated (BoundedCoherentDerived D.X.X)]
    [Linear k (BoundedCoherentDerived D.X.X)]
    [PreservesFiniteLimits (Scheme.Modules.pullback D.sigmaIso.hom)]
    {hCore : CoreBundleCoherence D}
    {T sigmaStar : BoundedCoherentDerived D.X.X ≌ BoundedCoherentDerived D.X.X}
    [T.functor.Additive] [T.functor.CommShift ℤ] [T.functor.IsTriangulated]
    [T.inverse.Additive] [T.inverse.CommShift ℤ] [T.inverse.IsTriangulated]
    [sigmaStar.functor.Additive] [sigmaStar.functor.CommShift ℤ] [sigmaStar.functor.IsTriangulated]
    [sigmaStar.inverse.Additive] [sigmaStar.inverse.CommShift ℤ] [sigmaStar.inverse.IsTriangulated]
    (_ : PrintedInputsThm11 D hCore T sigmaStar) :
    ∀ lam hlam, IsCoherent (D.S_bundle lam hlam) :=
  bundleCoherence D hCore

/-- Exceptionality follows by evaluating the self profile. -/
theorem PrintedInputsThm11.bbw_irr_exceptional {D : E6AdjointObjects k}
    [HasZeroObject (BoundedCoherentDerived D.X.X)]
    [HasShift (BoundedCoherentDerived D.X.X) ℤ]
    [Preadditive (BoundedCoherentDerived D.X.X)]
    [∀ n : ℤ, (shiftFunctor (BoundedCoherentDerived D.X.X) n).Additive]
    [Pretriangulated (BoundedCoherentDerived D.X.X)]
    [Linear k (BoundedCoherentDerived D.X.X)]
    [PreservesFiniteLimits (Scheme.Modules.pullback D.sigmaIso.hom)]
    {hCore : CoreBundleCoherence D}
    {T sigmaStar : BoundedCoherentDerived D.X.X ≌ BoundedCoherentDerived D.X.X}
    [T.functor.Additive] [T.functor.CommShift ℤ] [T.functor.IsTriangulated]
    [T.inverse.Additive] [T.inverse.CommShift ℤ] [T.inverse.IsTriangulated]
    [sigmaStar.functor.Additive] [sigmaStar.functor.CommShift ℤ] [sigmaStar.functor.IsTriangulated]
    [sigmaStar.inverse.Additive] [sigmaStar.inverse.CommShift ℤ] [sigmaStar.inverse.IsTriangulated]
    (P : PrintedInputsThm11 D hCore T sigmaStar) (X : Obj)
    (h : X.1 = .O ∨ ∃ a, 1 ≤ a ∧ a ≤ 3 ∧ (X.1 = .S1 a ∨ X.1 = .S6 a)) :
    IsExceptional k (namedObj D hCore P.cohAll T X) := by
  obtain ⟨⟨e⟩, hoff⟩ := P.bbw_irr_single_trivial_ext X X 0 (self_profile X h)
  refine ⟨⟨?_⟩, hoff⟩
  exact (CategoryTheory.Linear.homCongr k (Iso.refl _)
    ((shiftFunctorZero _ ℤ).app (namedObj D hCore P.cohAll T X)).symm).trans e

end Setup

end E6Adjoint.Pinning
