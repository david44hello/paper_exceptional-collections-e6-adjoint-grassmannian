-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Foundations.TriangulatedSOD
public import E6Adjoint.Foundations.GluedVectorBundle
public import E6Adjoint.Foundations.GroupSchemeHomogeneous
public import E6Adjoint.Geometry.E6RootAndHomogeneous
public import E6Adjoint.Derived.DGAndQuiverE6

@[expose] public section

/-!
# Conditional conclusions for Theorems 1.1 and 1.2

The statements use the supplied geometric data. The invariance is for the
diagram involution, and minimality compares decompositions of length 11.
The natural isomorphisms below do not impose additional shift equations.

- **Theorem 1.1(1):** `ℬ₀` is `σ^*`-invariant and extends to a `σ^*`-invariant rectangular
  Lefschetz exceptional collection `𝒩 = ⟨ℬ₀(0), ..., ℬ₀(10)⟩` of length `66` in `D^b(X)`.
- **Theorem 1.1(2):** Adjoining the six rank-`56` bundles `𝒮^{3ω₁}(0,1,2)` and
  `𝒮^{3ω₆}(1,2,3)` in the exact 72-object acyclic ordering `𝒞₁` gives a **full exceptional
  collection** of `72` pure vector bundles of ranks `≤ 56` in `D^b(X)`.
- **Theorem 1.1(3):** Rearranging twists to `𝒜'_0(0,1,2)` and `ℬ'_0(3..10)` yields a
  **minimal full Lefschetz decomposition** `ℒ_min` ([KS20, Def 1.4, Def 2.3]), and
  right-mutating `(𝒮^{3ω₆}, 𝒮^{3ω₁}(-2))` past `⟨𝒮^{2ω₁}(-1), 𝒮^{ω₁}⟩` yields a literal
  prefix-truncated full Lefschetz exceptional collection with support partition `(8, 8, 8, 6^8)`
  ([KS20, Def 1.3]) and `M₇ ≅ 𝒮^{3ω₆}`.
- **Theorem 1.2(1):** `E := 𝒮^{3ω₁}(-1)` and `F := 𝒮^{3ω₆}(-1)` lie directly in `ℛ = 𝒩^⊥`,
  are mutually orthogonal, and `τ_ℛ^m(E) ≅ L_𝒩(𝒮^{3ω₁}(m-1))`,
  `τ_ℛ^m(F) ≅ L_𝒩(𝒮^{3ω₆}(m-1))` for all `0 ≤ m ≤ 11`.
- **Theorem 1.2(2):** Natural isomorphisms of the given functors on `ℛ`:
  `τ_ℛ ≅ 𝕊_ℛ[1]`, `τ_ℛ^6 ≅ σ^*[11]`, `τ_ℛ^{12} ≅ [22]`, `𝕊_ℛ^6 ≅ σ^*[5]`, `𝕊_ℛ^{12} ≅ [10]`,
  and `τ_ℛ^6(F) ≅ E[11]`, `τ_ℛ^6(E) ≅ F[11]`.
- **Theorem 1.2(3):** `𝒞₆ = (τ_ℛ² F, τ_ℛ³ F, τ_ℛ E, τ_ℛ⁴ F, τ_ℛ² E, τ_ℛ³ E)` is a full
  6-object exceptional collection of `ℛ`, mutated to a strong bipartite tilting collection
  `(T₁, ..., T₆)` with `End_ℛ(⨁ T_i) ≃ₐ[k] k Q_{E_6}`, yielding an exact equivalence
  `ℛ ≃ D^b(E₆)` ([KS21, Conjecture 1.8] for `E₆`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Pretriangulated
open E6Adjoint.Triangulated E6Adjoint.Bundles E6Adjoint.GroupScheme
open E6Adjoint.Geometry E6Adjoint.Derived

namespace E6Adjoint.MainStatements

universe u

/-- Iterate an endofunctor `F : C ⥤ C` `n` times (`F^0 = 𝟭 C`, `F^{n+1} = F^n ⋙ F`). -/
def functorPow {C : Type*} [Category C] (F : C ⥤ C) : ℕ → (C ⥤ C)
  | 0 => 𝟭 C
  | n + 1 => functorPow F n ⋙ F

/-- Coherence is preserved under isomorphism of `𝒪_X`-modules. -/
theorem isCoherent_of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (hM : IsCoherent M) : IsCoherent N := by
  let eApp : ∀ U : X.Opens, M.val.obj (Opposite.op U) →ₗ[Γ(X, U)] N.val.obj (Opposite.op U) :=
    fun U => (e.hom.val.app (Opposite.op U)).hom
  let eInv : ∀ U : X.Opens, N.val.obj (Opposite.op U) →ₗ[Γ(X, U)] M.val.obj (Opposite.op U) :=
    fun U => (e.inv.val.app (Opposite.op U)).hom
  have hnat_inv : ∀ {U V : X.Opens} (h : V ≤ U) (x : M.val.obj (Opposite.op U)),
      eApp V (M.val.map (homOfLE h).op x) = N.val.map (homOfLE h).op (eApp U x) := fun {U V} h x =>
    congrArg (fun φ => φ x) (e.hom.val.naturality (homOfLE h).op)
  have hnat_hom : ∀ {U V : X.Opens} (h : V ≤ U) (x : N.val.obj (Opposite.op U)),
      eInv V (N.val.map (homOfLE h).op x) = M.val.map (homOfLE h).op (eInv U x) := fun {U V} h x =>
    congrArg (fun φ => φ x) (e.inv.val.naturality (homOfLE h).op)
  have hcancel : ∀ {U : X.Opens} (x : N.val.obj (Opposite.op U)),
      eApp U (eInv U x) = x := fun {U} x =>
    congrArg (fun φ : N ⟶ N => (φ.val.app (Opposite.op U)) x) e.inv_hom_id
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨V, hxV, hVT, m, s, hgen⟩ := hM.1 x hx
    refine ⟨V, hxV, hVT, m, fun a => eApp V (s a), fun W hWV t y => ?_⟩
    obtain ⟨W', hyW', hW'W, c, hrepr⟩ := hgen W hWV (eInv W t) y
    refine ⟨W', hyW', hW'W, c, ?_⟩
    have h1 : N.val.map (homOfLE hW'W).op t = eApp W' (eInv W' (N.val.map (homOfLE hW'W).op t)) :=
      (hcancel (U := W') (N.val.map (homOfLE hW'W).op t)).symm
    have h2 : eInv W' (N.val.map (homOfLE hW'W).op t) =
        ∑ a : Fin m, c a • M.val.map (homOfLE (hW'W.trans hWV)).op (s a) :=
      (hnat_hom hW'W t).trans hrepr
    have h3 : eApp W' (∑ a : Fin m, c a • M.val.map (homOfLE (hW'W.trans hWV)).op (s a)) =
        ∑ a : Fin m, c a • N.val.map (homOfLE (hW'W.trans hWV)).op (eApp V (s a)) :=
      (map_sum (eApp W') _ _).trans
        (Finset.sum_congr rfl fun a _ =>
          (map_smul (eApp W') (c a) _).trans (congrArg (c a • ·) (hnat_inv (hW'W.trans hWV) (s a))))
    exact h1.trans ((congrArg (eApp W') h2).trans h3)
  · intro U m s x hx
    obtain ⟨V, hxV, hVU, p, rels, hrel_zero, hrel_gen⟩ :=
      hM.2 U m (fun a => eInv U (s a)) x hx
    refine ⟨V, hxV, hVU, p, rels, ?_, ?_⟩
    · intro j
      have h1 : eApp V (∑ a : Fin m, rels j a • M.val.map (homOfLE hVU).op (eInv U (s a))) = 0 :=
        (congrArg (eApp V) (hrel_zero j)).trans (map_zero _)
      have h2 : eApp V (∑ a : Fin m, rels j a • M.val.map (homOfLE hVU).op (eInv U (s a))) =
          ∑ a : Fin m, rels j a • N.val.map (homOfLE hVU).op (s a) :=
        (map_sum (eApp V) _ _).trans
          (Finset.sum_congr rfl fun a _ =>
            (map_smul (eApp V) (rels j a) _).trans
              (congrArg (rels j a • ·) ((hnat_inv hVU (eInv U (s a))).trans
                (congrArg (N.val.map (homOfLE hVU).op) (hcancel (U := U) (s a))))))
      exact h2.symm.trans h1
    · intro W hWV a ha y
      have h1 : eInv W (∑ i : Fin m, a i • N.val.map (homOfLE (hWV.trans hVU)).op (s i)) = 0 :=
        (congrArg (eInv W) ha).trans (map_zero _)
      have h2 : eInv W (∑ i : Fin m, a i • N.val.map (homOfLE (hWV.trans hVU)).op (s i)) =
          ∑ i : Fin m, a i • M.val.map (homOfLE (hWV.trans hVU)).op (eInv U (s i)) :=
        (map_sum (eInv W) _ _).trans
          (Finset.sum_congr rfl fun i _ =>
            (map_smul (eInv W) (a i) _).trans (congrArg (a i • ·) (hnat_hom (hWV.trans hVU) (s i))))
      exact hrel_gen W hWV a (h2.symm.trans h1) y

/-- Any coherent `𝒪_X`-module `M` embeds in degree `0` as an object of `BoundedCoherentDerived X`. -/
theorem singleObj_isBoundedCoherent {X : Scheme.{u}} (M : X.Modules) (hM : IsCoherent M) :
    isBoundedCoherent X
      (letI := schemeHasDerivedCategory X
       (DerivedCategory.singleFunctor X.Modules 0).obj M) := by
  let := schemeHasDerivedCategory X
  constructor
  · intro i
    by_cases hi : i = 0
    · subst hi
      let eIso : M ≅ (DerivedCategory.homologyFunctor X.Modules 0).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj M) :=
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules 0).app M).symm
      exact isCoherent_of_iso eIso hM
    · have hz : IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj M)) :=
        E6Adjoint.Derived.isZero_homologyFunctor_singleFunctor M i hi
      have hzero : ∀ {V : X.Opens} (u : ((DerivedCategory.homologyFunctor X.Modules i).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj M)).val.obj (Opposite.op V)), u = 0 := by
        intro V u
        have hid : 𝟙 ((DerivedCategory.homologyFunctor X.Modules i).obj
            ((DerivedCategory.singleFunctor X.Modules 0).obj M)) = 0 := hz.eq_of_src _ _
        exact congrArg (fun φ : _ ⟶ _ => (φ.val.app (Opposite.op V)) u) hid
      refine ⟨fun x _ => ⟨⊤, trivial, le_rfl, 0, Fin.elim0, fun W _ t y =>
        ⟨W, y.2, le_rfl, Fin.elim0, by simp only [Fin.sum_univ_zero]; exact hzero _⟩⟩,
        fun U m s x hx => ⟨U, hx, le_rfl, m, fun j i => if j = i then 1 else 0,
          fun j => hzero _,
          fun W _ a _ y => ⟨W, y.2, le_rfl, a, fun j => by
            rw [Finset.sum_eq_single j]
            · simp [res]
            · intro l _ hlj; simp [hlj]
            · intro hj; exact absurd (Finset.mem_univ j) hj⟩⟩⟩
  · refine ⟨0, 0, fun i hi => ?_⟩
    exact E6Adjoint.Derived.isZero_homologyFunctor_singleFunctor M i (by omega)

/-- Embed any coherent `𝒪_X`-module `M` as an object of `BoundedCoherentDerived X`. -/
def pureCohObj {X : Scheme.{u}} (M : X.Modules) (hM : IsCoherent M) :
    BoundedCoherentDerived X :=
  letI := schemeHasDerivedCategory X
  ⟨(DerivedCategory.singleFunctor X.Modules 0).obj M, singleObj_isBoundedCoherent M hM⟩

section Theorems

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
variable (D : E6AdjointObjects k)
variable [HasZeroObject (BoundedCoherentDerived D.X.X)]
  [HasShift (BoundedCoherentDerived D.X.X) ℤ]
  [Preadditive (BoundedCoherentDerived D.X.X)]
  [∀ n : ℤ, (shiftFunctor (BoundedCoherentDerived D.X.X) n).Additive]
  [Pretriangulated (BoundedCoherentDerived D.X.X)]
  [Linear k (BoundedCoherentDerived D.X.X)]

/-- Explicit bundle helper for `𝒮^{a ω₁}(t)` and `𝒮^{a ω₆}(t)` (`a : ℕ`, `t : ℤ`) in `D^b(X)`. -/
def Sw1Obj (a : ℕ) (t : ℤ)
    (hCoh : IsCoherent (D.S_bundleTwist ((a : ℤ) • fundWeight 0)
      (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [fundWeight, Pi.single_apply]) t)) :
    BoundedCoherentDerived D.X.X :=
  pureCohObj _ hCoh

def Sw6Obj (a : ℕ) (t : ℤ)
    (hCoh : IsCoherent (D.S_bundleTwist ((a : ℤ) • fundWeight 5)
      (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [fundWeight, Pi.single_apply]) t)) :
    BoundedCoherentDerived D.X.X :=
  pureCohObj _ hCoh

/-- Twist `M(t)` of an object `M ∈ D^b(X)` via the twist autoequivalence `T = - ⊗ 𝒪_X(1)`. -/
def twistByInt (T : BoundedCoherentDerived D.X.X ≌ BoundedCoherentDerived D.X.X)
    (t : ℤ) (M : BoundedCoherentDerived D.X.X) : BoundedCoherentDerived D.X.X :=
  if 0 ≤ t then Nat.iterate T.functor.obj t.toNat M
  else Nat.iterate T.inverse.obj (-t).toNat M

/-- **Exact Starting Block `ℬ₀` of the paper (§1.1):**
`ℬ₀ = (𝒪_X, T̃_X, 𝒮^{ω₁}, 𝒮^{ω₆}, 𝒮^{2ω₁}, 𝒮^{2ω₆})` (ranks `1, 22, 6, 6, 21, 21`). -/
def blockB0
    (O_obj Ttilde_obj Sw1_obj Sw6_obj S2w1_obj S2w6_obj : BoundedCoherentDerived D.X.X) :
    Fin 6 → BoundedCoherentDerived D.X.X :=
  ![O_obj, Ttilde_obj, Sw1_obj, Sw6_obj, S2w1_obj, S2w6_obj]

/-- Rectangular Lefschetz subcategory `𝒩 = ⟨ℬ₀(0), ..., ℬ₀(10)⟩` of length `66`. -/
abbrev rectLefschetzSpan
    (T : BoundedCoherentDerived D.X.X ≌ BoundedCoherentDerived D.X.X)
    (B0 : Fin 6 → BoundedCoherentDerived D.X.X) :
    ObjectProperty (BoundedCoherentDerived D.X.X) :=
  triangulatedSpan fun Y =>
    ∃ (t : Fin 11) (i : Fin 6), Y = Nat.iterate T.functor.obj t.1 (B0 i)

/-- **Exact 72-Object Collection `𝒞₁` of Theorem 1.1(2)** in the exact acyclic ordering
of `exceptional_collections_e6_adjoint_grassmannian.tex` (§1.1):
- Twist 0 (6): `𝒪, T̃, 𝒮^{ω₁}, 𝒮^{ω₆}, 𝒮^{2ω₆}, 𝒮^{2ω₁}`
- Twist 1 (6): `𝒪(1), T̃(1), 𝒮^{ω₆}(1), 𝒮^{2ω₆}(1), 𝒮^{3ω₆}(1), 𝒮^{ω₁}(1)`
- Twist 2 (8): `𝒪(2), T̃(2), 𝒮^{ω₆}(2), 𝒮^{2ω₆}(2), 𝒮^{3ω₆}(2), 𝒮^{3ω₁}(0), 𝒮^{2ω₁}(1), 𝒮^{ω₁}(2)`
- Twist 3 (10): `𝒪(3), T̃(3), 𝒮^{ω₆}(3), 𝒮^{2ω₆}(3), 𝒮^{3ω₆}(3), 𝒮^{3ω₁}(1), 𝒮^{2ω₁}(2), 𝒮^{3ω₁}(2), 𝒮^{ω₁}(3), 𝒮^{2ω₁}(3)`
- Twists 4..10 (42): `ℬ₀(4), ..., ℬ₀(10)`. -/
def collectionC1
    (T : BoundedCoherentDerived D.X.X ≌ BoundedCoherentDerived D.X.X)
    (O_obj Ttilde_obj Sw1_obj Sw6_obj S2w1_obj S2w6_obj S3w1_obj S3w6_obj :
      BoundedCoherentDerived D.X.X) : Fin 72 → BoundedCoherentDerived D.X.X :=
  let tw (n : ℕ) (M : BoundedCoherentDerived D.X.X) := Nat.iterate T.functor.obj n M
  let head30 : Fin 30 → BoundedCoherentDerived D.X.X :=
    ![ O_obj, Ttilde_obj, Sw1_obj, Sw6_obj, S2w6_obj, S2w1_obj,
       tw 1 O_obj, tw 1 Ttilde_obj, tw 1 Sw6_obj, tw 1 S2w6_obj, tw 1 S3w6_obj, tw 1 Sw1_obj,
       tw 2 O_obj, tw 2 Ttilde_obj, tw 2 Sw6_obj, tw 2 S2w6_obj, tw 2 S3w6_obj,
         S3w1_obj, tw 1 S2w1_obj, tw 2 Sw1_obj,
       tw 3 O_obj, tw 3 Ttilde_obj, tw 3 Sw6_obj, tw 3 S2w6_obj, tw 3 S3w6_obj,
         tw 1 S3w1_obj, tw 2 S2w1_obj, tw 2 S3w1_obj, tw 3 Sw1_obj, tw 3 S2w1_obj ]
  let B0 := blockB0 D O_obj Ttilde_obj Sw1_obj Sw6_obj S2w1_obj S2w6_obj
  fun idx =>
    if h : idx.1 < 30 then head30 ⟨idx.1, h⟩
    else
      let rem := idx.1 - 30
      let t := 4 + rem / 6
      let p : Fin 6 := ⟨rem % 6, Nat.mod_lt _ (by omega)⟩
      tw t (B0 p)

lemma isLP2Dominant_nsmul_omega1 (a : ℕ) : IsLP2Dominant (a • fundWeight 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [fundWeight]

lemma isLP2Dominant_nsmul_omega6 (a : ℕ) : IsLP2Dominant (a • fundWeight 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [fundWeight]

lemma isLP2Dominant_sigma (lam : E6Weight) (hlam : IsLP2Dominant lam) :
    IsLP2Dominant (sigmaWeight lam) := by
  rcases hlam with ⟨h0, h2, h3, h4, h5⟩
  exact ⟨h5, h4, h3, h2, h0⟩

/-- Coherence and `G`-equivariance witnesses for the eight core bundles of the paper
(`𝒪_X, T̃_X, 𝒮^{a ω₁}, 𝒮^{a ω₆}` for `a = 1, 2, 3`), tying the derived-category objects
directly to `D : E6AdjointObjects k` (including `E₆`-equivariance of `T̃_X`). -/
structure CoreBundleCoherence (D : E6AdjointObjects k) : Prop where
  cohO : IsCoherent (structureSheaf D.X.X)
  cohTtilde : IsCoherent D.tildeTangent
  equivTtilde : ∃ M : EquivariantModule D.X.action,
    Nonempty (M.module ≅ cast (congrArg Scheme.Modules D.X.hX.symm) D.tildeTangent)
  contactExt : ∃ (ι : structureSheaf D.X.X ⟶ D.tildeTangent)
    (π : D.tildeTangent ⟶ D.tangentBundle), IsNonSplitExtension ι π
  cohSw1 : IsCoherent (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1))
  cohSw6 : IsCoherent (D.S_bundle (1 • fundWeight 5) (isLP2Dominant_nsmul_omega6 1))
  cohS2w1 : IsCoherent (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2))
  cohS2w6 : IsCoherent (D.S_bundle (2 • fundWeight 5) (isLP2Dominant_nsmul_omega6 2))
  cohS3w1 : IsCoherent (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3))
  cohS3w6 : IsCoherent (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3))

/-- Compatibility of the twist autoequivalence `T = - ⊗ 𝒪_X(1)` and the non-trivial outer
involution `sigmaStar = σ^*` on `D^b(X)` with the geometric bundles `D.S_bundleTwist`,
`D.sigmaIso` (order 2), and the Dynkin diagram swap `σ^*(𝒮^λ) ≅ 𝒮^{σ(λ)}` (in particular
swapping `𝒮^{ω₁} ↔ 𝒮^{ω₆}`). -/
def IsGeometricTwistAndSigma
    [PreservesFiniteLimits (Scheme.Modules.pullback D.sigmaIso.hom)]
    (T sigmaStar : BoundedCoherentDerived D.X.X ≌ BoundedCoherentDerived D.X.X) : Prop :=
  (∀ (lam : E6Weight) (hlam : IsLP2Dominant lam) (t : ℤ)
      (h1 : IsCoherent (D.S_bundle lam hlam))
      (h2 : IsCoherent (D.S_bundleTwist lam hlam t)),
    Nonempty (twistByInt D T t (pureCohObj (D.S_bundle lam hlam) h1) ≅
      pureCohObj (D.S_bundleTwist lam hlam t) h2)) ∧
  D.sigmaIso.hom ≫ D.sigmaIso.hom = 𝟙 D.X.X ∧
  (∀ K : BoundedCoherentDerived D.X.X,
    letI := schemeHasDerivedCategory D.X.X
    Nonempty ((sigmaStar.functor.obj K).obj ≅
      (exactDerivedPullback D.sigmaIso.hom).obj K.obj)) ∧
  (∀ (lam : E6Weight) (hlam : IsLP2Dominant lam)
      (h1 : IsCoherent (D.S_bundle lam hlam))
      (h2 : IsCoherent (D.S_bundle (sigmaWeight lam) (isLP2Dominant_sigma lam hlam))),
    Nonempty (sigmaStar.functor.obj (pureCohObj (D.S_bundle lam hlam) h1) ≅
      pureCohObj (D.S_bundle (sigmaWeight lam) (isLP2Dominant_sigma lam hlam)) h2))

/-- **Statement of Theorem 1.1(1)–(3) of the paper on real geometric objects in `D^b(X)`:**
all three parts (`σ^*`-invariant rectangular Lefschetz collection `𝒩` of length 66,
full 72-object pure-bundle exceptional collection `𝒞₁` of ranks `≤ 56`, and minimal full
Lefschetz decomposition `ℒ_min` + right-mutated literal prefix-truncated minimal full Lefschetz
exceptional collection of support partition `(8, 8, 8, 6^8)`), wired directly to the homogeneous
bundles `D.S_bundle` and contact extension `D.tildeTangent`. -/
def Theorem_1_1_Statement
    [PreservesFiniteLimits (Scheme.Modules.pullback D.sigmaIso.hom)]
    (hCore : CoreBundleCoherence D)
    (T sigmaStar : BoundedCoherentDerived D.X.X ≌ BoundedCoherentDerived D.X.X)
    (hH : LeftAdmissibleData (triangulatedSpan (fun Y =>
      Y = T.inverse.obj (pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1) ∨
      Y = pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1))) : Prop :=
  IsGeometricTwistAndSigma D T sigmaStar →
  let O_obj := pureCohObj (structureSheaf D.X.X) hCore.cohO
  let Ttilde_obj := pureCohObj D.tildeTangent hCore.cohTtilde
  let Sw1_obj := pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1
  let Sw6_obj := pureCohObj (D.S_bundle (1 • fundWeight 5) (isLP2Dominant_nsmul_omega6 1)) hCore.cohSw6
  let S2w1_obj := pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1
  let S2w6_obj := pureCohObj (D.S_bundle (2 • fundWeight 5) (isLP2Dominant_nsmul_omega6 2)) hCore.cohS2w6
  let S3w1_obj := pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1
  let S3w6_obj := pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6
  let B0 := blockB0 D O_obj Ttilde_obj Sw1_obj Sw6_obj S2w1_obj S2w6_obj
  let B0Span := triangulatedSpan (fun Y => ∃ i : Fin 6, Y = B0 i)
  let N := rectLefschetzSpan D T B0
  let C1 := collectionC1 D T O_obj Ttilde_obj Sw1_obj Sw6_obj S2w1_obj S2w6_obj S3w1_obj S3w6_obj
  let A'0 : Fin 8 → BoundedCoherentDerived D.X.X :=
    ![ O_obj, Ttilde_obj, Sw6_obj, S2w6_obj, S3w6_obj,
       T.inverse.obj (T.inverse.obj S3w1_obj), T.inverse.obj S2w1_obj, Sw1_obj ]
  let B'0 : Fin 6 → BoundedCoherentDerived D.X.X :=
    ![ O_obj, Ttilde_obj, Sw6_obj, S2w6_obj, T.inverse.obj S2w1_obj, Sw1_obj ]
  let Lmin : Fin 11 → ObjectProperty (BoundedCoherentDerived D.X.X) :=
    fun t => if t.1 < 3 then triangulatedSpan (fun Y => ∃ i : Fin 8, Y = A'0 i)
             else triangulatedSpan (fun Y => ∃ i : Fin 6, Y = B'0 i)
  let M7 := rightMutationObj hH S3w6_obj
  let M8 := rightMutationObj hH (T.inverse.obj (T.inverse.obj S3w1_obj))
  let A_mut : Fin 8 → BoundedCoherentDerived D.X.X :=
    ![ O_obj, Ttilde_obj, Sw6_obj, S2w6_obj, T.inverse.obj S2w1_obj, Sw1_obj, M7, M8 ]
  let supp : Fin 11 → ℕ := ![8, 8, 8, 6, 6, 6, 6, 6, 6, 6, 6]
  -- (1) σ^*-invariant rectangular Lefschetz exceptional collection of length 66
  (IsAutoEquivInvariant sigmaStar B0Span ∧
   IsAutoEquivInvariant sigmaStar N ∧
   IsRectangularLefschetz T (fun _ : Fin 11 => B0Span) ∧
   IsExceptionalCollection k (fun idx : Fin 66 =>
     Nat.iterate T.functor.obj (idx.1 / 6) (B0 ⟨idx.1 % 6, Nat.mod_lt _ (by omega)⟩))) ∧
  -- (2) Full exceptional collection C1 of 72 pure vector bundles of ranks ≤ 56
  (IsFullExceptionalCollection k C1 ∧
   ∀ idx : Fin 72,
     IsPureVectorBundle D.X.X (C1 idx) ∧
     ∃ r : ℕ, r ≤ 56 ∧
       IsLocallyFreeOfRank
         (letI := schemeHasDerivedCategory D.X.X
          (DerivedCategory.homologyFunctor D.X.X.Modules 0).obj (C1 idx).obj) r) ∧
  -- (3) Minimal full Lefschetz decomposition L_min & mutated prefix-truncated collection (8,8,8,6^8)
  (IsMinimalLefschetzDecomposition T (by omega : 0 < 11) Lmin ∧
   Nonempty (M7 ≅ S3w6_obj) ∧
   IsFullPrefixTruncatedLefschetzCollection k T A_mut supp)

/-- **Statement of Theorem 1.2(1)–(3) of the paper (Residual Category `ℛ ≃ D^b(E₆)`
and [KS21, Conjecture 1.8] for `E₆`), wired directly to `D : E6AdjointObjects k`:**
- (1) `E = 𝒮^{3ω₁}(-1)` and `F = 𝒮^{3ω₆}(-1)` lie directly in `ℛ = 𝒩^⊥`, are mutually
  orthogonal, and `τ_ℛ^m(E) ≅ L_𝒩(𝒮^{3ω₁}(m-1))`, `τ_ℛ^m(F) ≅ L_𝒩(𝒮^{3ω₆}(m-1))` (`0 ≤ m ≤ 11`).
- (2) Natural isomorphisms of the given functors `τ_ℛ ≅ 𝕊_ℛ[1]`, `τ_ℛ^6 ≅ σ^*[11]`, `τ_ℛ^{12} ≅ [22]`,
  `𝕊_ℛ^6 ≅ σ^*[5]`, `𝕊_ℛ^{12} ≅ [10]`, and `τ_ℛ^6(F) ≅ E[11]`, `τ_ℛ^6(E) ≅ F[11]`.
- (3) Full 6-object exceptional collection `𝒞₆`, strong bipartite tilting collection
  `(T₁, ..., T₆)` with `End_ℛ(⨁ T_i) ≃ₐ[k] k Q_{E_6}`, and exact triangulated equivalence
  `ℛ ≃ D^b(E₆)`. -/
def Theorem_1_2_Statement
    [PreservesFiniteLimits (Scheme.Modules.pullback D.sigmaIso.hom)]
    (hCore : CoreBundleCoherence D)
    (T sigmaStar : BoundedCoherentDerived D.X.X ≌ BoundedCoherentDerived D.X.X)
    (B0 := blockB0 D
      (pureCohObj (structureSheaf D.X.X) hCore.cohO)
      (pureCohObj D.tildeTangent hCore.cohTtilde)
      (pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1)
      (pureCohObj (D.S_bundle (1 • fundWeight 5) (isLP2Dominant_nsmul_omega6 1)) hCore.cohSw6)
      (pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1)
      (pureCohObj (D.S_bundle (2 • fundWeight 5) (isLP2Dominant_nsmul_omega6 2)) hCore.cohS2w6))
    (hN : RightAdmissibleData (rectLefschetzSpan D T B0))
    (ℛ := residualCategory (rectLefschetzSpan D T B0))
    [HasZeroObject ℛ.FullSubcategory]
    [HasShift ℛ.FullSubcategory ℤ]
    [Preadditive ℛ.FullSubcategory]
    [∀ n : ℤ, (shiftFunctor ℛ.FullSubcategory n).Additive]
    [Pretriangulated ℛ.FullSubcategory]
    [Linear k ℛ.FullSubcategory]
    [HasFiniteBiproducts ℛ.FullSubcategory]
    (tauR sigmaR : ℛ.FullSubcategory ≌ ℛ.FullSubcategory)
    (serreR : SerreFunctorData k ℛ.FullSubcategory)
    (hB0 : RightAdmissibleData (triangulatedSpan (fun Y => ∃ i : Fin 6, Y = B0 i))) : Prop :=
  letI := HasDerivedCategory.standard (ModuleCat.{u} (PathAlgebra k E6Bipartite))
  letI : Linear k (ModuleCat.{u} (PathAlgebra k E6Bipartite)) :=
    { homModule := fun M N =>
        let sm : k → (M ⟶ N) → (M ⟶ N) := fun r f => ModuleCat.ofHom
          { toFun := fun x => algebraMap k (PathAlgebra k E6Bipartite) r • f.hom x
            map_add' := fun x y => by rw [map_add, smul_add]
            map_smul' := fun a x => by
              rw [map_smul, RingHom.id_apply, ← mul_smul, ← mul_smul, Algebra.commutes] }
        { smul := sm
          one_smul := fun f => ModuleCat.hom_ext (LinearMap.ext fun x => by
            show algebraMap k (PathAlgebra k E6Bipartite) 1 • f.hom x = f.hom x
            rw [map_one, one_smul])
          mul_smul := fun r s f => ModuleCat.hom_ext (LinearMap.ext fun x => by
            show algebraMap k (PathAlgebra k E6Bipartite) (r * s) • f.hom x =
              algebraMap k (PathAlgebra k E6Bipartite) r •
                (algebraMap k (PathAlgebra k E6Bipartite) s • f.hom x)
            rw [map_mul, mul_smul])
          smul_zero := fun r => ModuleCat.hom_ext (LinearMap.ext fun x => by
            show algebraMap k (PathAlgebra k E6Bipartite) r • (0 : N) = 0; exact smul_zero _)
          smul_add := fun r f g => ModuleCat.hom_ext (LinearMap.ext fun x => by
            show algebraMap k (PathAlgebra k E6Bipartite) r • (f.hom x + g.hom x) =
              algebraMap k (PathAlgebra k E6Bipartite) r • f.hom x +
              algebraMap k (PathAlgebra k E6Bipartite) r • g.hom x
            exact smul_add _ _ _)
          add_smul := fun r s f => ModuleCat.hom_ext (LinearMap.ext fun x => by
            show algebraMap k (PathAlgebra k E6Bipartite) (r + s) • f.hom x =
              algebraMap k (PathAlgebra k E6Bipartite) r • f.hom x +
              algebraMap k (PathAlgebra k E6Bipartite) s • f.hom x
            rw [map_add, add_smul])
          zero_smul := fun f => ModuleCat.hom_ext (LinearMap.ext fun x => by
            show algebraMap k (PathAlgebra k E6Bipartite) 0 • f.hom x = 0
            rw [map_zero, zero_smul]) }
      smul_comp := fun _ _ _ r f g => ModuleCat.hom_ext (LinearMap.ext fun x => by
        show g.hom (algebraMap k (PathAlgebra k E6Bipartite) r • f.hom x) =
          algebraMap k (PathAlgebra k E6Bipartite) r • g.hom (f.hom x)
        exact g.hom.map_smul _ _)
      comp_smul := fun _ _ _ f r g => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) }
  letI : Linear k (DbE6 k) :=
    { homModule := fun X Y =>
        { smul := fun r f => ⟨r • f.hom⟩
          one_smul := fun f => by ext; exact one_smul k f.hom
          mul_smul := fun r s f => by ext; exact mul_smul r s f.hom
          smul_zero := fun r => by ext; exact smul_zero r
          smul_add := fun r f g => by ext; exact smul_add r f.hom g.hom
          add_smul := fun r s f => by ext; exact add_smul r s f.hom
          zero_smul := fun f => by ext; exact zero_smul k f.hom }
      smul_comp := fun X Y Z r f g => by ext; exact Linear.smul_comp X.obj Y.obj Z.obj r f.hom g.hom
      comp_smul := fun X Y Z f r g => by ext; exact Linear.comp_smul X.obj Y.obj Z.obj f.hom r g.hom }
  IsGeometricTwistAndSigma D T sigmaStar →
  (∀ A : ℛ.FullSubcategory,
    Nonempty ((tauR.functor.obj A).obj ≅ inducedPolarizationObj T hB0 A.obj)) →
  Nonempty (sigmaR.functor ⋙ ℛ.ι ≅ ℛ.ι ⋙ sigmaStar.functor) →
  let S3w1_obj := pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1
  let S3w6_obj := pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6
  let E := T.inverse.obj S3w1_obj
  let F := T.inverse.obj S3w6_obj
  ∃ (hE : ℛ E) (hF : ℛ F),
    let ER : ℛ.FullSubcategory := ⟨E, hE⟩
    let FR : ℛ.FullSubcategory := ⟨F, hF⟩
    let C6 : Fin 6 → ℛ.FullSubcategory :=
      ![ (functorPow tauR.functor 2).obj FR,
         (functorPow tauR.functor 3).obj FR,
         (functorPow tauR.functor 1).obj ER,
         (functorPow tauR.functor 4).obj FR,
         (functorPow tauR.functor 2).obj ER,
         (functorPow tauR.functor 3).obj ER ]
    -- (1) Mutual orthogonality & powers of τ_ℛ on E, F for 0 ≤ m ≤ 11
    ((∀ n : ℤ, Subsingleton (E ⟶ F⟦n⟧)) ∧
     (∀ n : ℤ, Subsingleton (F ⟶ E⟦n⟧)) ∧
     ∀ m : ℕ, m ≤ 11 →
       Nonempty (((functorPow tauR.functor m).obj ER).obj ≅
         leftMutationObj hN (twistByInt D T ((m : ℤ) - 1) S3w1_obj)) ∧
       Nonempty (((functorPow tauR.functor m).obj FR).obj ≅
         leftMutationObj hN (twistByInt D T ((m : ℤ) - 1) S3w6_obj))) ∧
    -- (2) Natural isomorphisms of the given functors on ℛ
    (Nonempty (tauR.functor ≅ serreR.equiv.functor ⋙ shiftFunctor ℛ.FullSubcategory (1 : ℤ)) ∧
     Nonempty (functorPow tauR.functor 6 ≅ sigmaR.functor ⋙ shiftFunctor ℛ.FullSubcategory (11 : ℤ)) ∧
     Nonempty (functorPow tauR.functor 12 ≅ shiftFunctor ℛ.FullSubcategory (22 : ℤ)) ∧
     Nonempty (functorPow serreR.equiv.functor 6 ≅ sigmaR.functor ⋙ shiftFunctor ℛ.FullSubcategory (5 : ℤ)) ∧
     Nonempty (functorPow serreR.equiv.functor 12 ≅ shiftFunctor ℛ.FullSubcategory (10 : ℤ)) ∧
     Nonempty ((functorPow tauR.functor 6).obj FR ≅ ER⟦(11 : ℤ)⟧) ∧
     Nonempty ((functorPow tauR.functor 6).obj ER ≅ FR⟦(11 : ℤ)⟧)) ∧
    -- (3) Full 6-object collection C₆, strong tilting collection T_col with End ≃ k Q_{E_6},
    --     and exact k-linear triangulated equivalence ℛ ≃ D^b(E₆)
    (IsFullExceptionalCollection k C6 ∧
     (∃ T_col : Fin 6 → ℛ.FullSubcategory,
       IsFullExceptionalCollection k T_col ∧
       IsStrongExceptionalCollection k T_col ∧
       Nonempty (End (⨁ T_col) ≃ₐ[k] PathAlgebra k E6Bipartite)) ∧
     ∃ (Φ : ℛ.FullSubcategory ≌ DbE6 k),
       ∃ (_ : Φ.functor.Additive) (_ : Φ.functor.Linear k) (_ : Φ.functor.CommShift ℤ),
         Φ.functor.IsTriangulated)

end Theorems

end E6Adjoint.MainStatements
