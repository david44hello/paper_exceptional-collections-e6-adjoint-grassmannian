-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- The adapted portions identified below retain their Apache License 2.0 terms.
module

public import E6Adjoint.Foundations.GluedVectorBundle
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

@[expose] public section

/-!
# Extensions of vector bundles

Lift a finite local frame of the quotient on one neighborhood. On every
smaller open, these same lifts together with a frame of the kernel give a
basis of the middle term. Apply this to the short exact sequence on `H⁰`.

Adapted from Dave Goel, `KPOrth/Purity/Stage2PurityFoundations.lean` (89–93, 121–389)
and `KPOrth/Purity/BundleOpsAndSubgroups.lean` (768–805, 833–884), revision
`a56f0a541c1a6becf0981c7c3ce2fd5e69749bbd`, Apache License 2.0.

The local lifting argument adapts The Stacks Project in Lean / axiom_stacks
(Axiom Math, https://stacks.axiommath.ai/, Apache License 2.0), as vendored
in that revision, `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/EpiLocallySurjective.lean`
(71–105, 140–154). Here we use Mathlib's characterization of the morphisms
inverted by sheafification and specialize the covering sieve to opens.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Pretriangulated

namespace E6Adjoint.Bundles

universe u

namespace BundleExtension

/-- Sheafifying the presheaf image of an epimorphism gives the entire target. -/
lemma locallySurjective_of_epi {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} R} (f : M ⟶ N) [Epi f] :
    PresheafOfModules.IsLocallySurjective J f.val := by
  let L := PresheafOfModules.sheafification.{u} (𝟙 R.obj)
  let adj := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)
  have he : Epi (L.map f.val) := by
    apply (epi_comp_iff_of_isIso _ (adj.counit.app N)).mp
    exact (congrArg Epi (adj.counit.naturality f)).mpr (epi_comp _ _)
  have hi : Epi (L.map (image.ι f.val)) :=
    epi_of_epi_fac (show L.map (factorThruImage f.val) ≫ L.map (image.ι f.val) = L.map f.val by
      rw [← Functor.map_comp, image.fac])
  let F := PresheafOfModules.toPresheaf.{u} R.obj
  have hw : J.W (F.map (image.ι f.val)) := by
    change (J.W.inverseImage (PresheafOfModules.toPresheaf.{u} R.obj)) (image.ι f.val)
    rw [PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms (𝟙 R.obj)]
    exact show IsIso (L.map (image.ι f.val)) from isIso_of_mono_of_epi _
  have hι := hw.isLocallySurjective
  have hπ : Presheaf.IsLocallySurjective J (F.map (factorThruImage f.val)) :=
    Presheaf.isLocallySurjective_of_surjective J _ fun U =>
      PresheafOfModules.surjective_of_epi (factorThruImage f.val) U
  change Presheaf.IsLocallySurjective J (F.map f.val)
  rw [← image.fac f.val, Functor.map_comp]
  exact Presheaf.isLocallySurjective_comp J _ _

variable {X : Scheme.{u}}

/-- A lift over a neighborhood remains a lift on any smaller open. -/
lemma restrict_lift {M N : X.Modules} (f : M ⟶ N) {U W V : X.Opens} (hWU : W ≤ U)
    (hVW : V ≤ W) {c : N.val.obj (op U)} {b : M.val.obj (op W)}
    (hb : (f.val.app (op W)).hom b = N.val.map (homOfLE hWU).op c) :
    (f.val.app (op V)).hom (M.val.map (homOfLE hVW).op b) =
      N.val.map (homOfLE (hVW.trans hWU)).op c := by
  refine (PresheafOfModules.naturality_apply f.val (homOfLE hVW).op b).trans ?_
  exact (congrArg (fun y => N.val.map (homOfLE hVW).op y) hb).trans
    (N.val.map_comp_apply (homOfLE hWU).op (homOfLE hVW).op c).symm

/-- Lift a finite family simultaneously near a point, inside a prescribed open `P`. -/
lemma lift_family {M N : X.Modules} (f : M ⟶ N) [hf : Epi f] {t : ℕ} {U P : X.Opens}
    (c : Fin t → N.val.obj (op U)) {x : X} (hxU : x ∈ U) (hxP : x ∈ P) :
    ∃ (W : X.Opens) (_ : x ∈ W) (_ : W ≤ P) (hWU : W ≤ U) (b : Fin t → M.val.obj (op W)),
      ∀ i, (f.val.app (op W)).hom (b i) = N.val.map (homOfLE hWU).op (c i) := by
  have hs := @locallySurjective_of_epi _ _ _ X.ringCatSheaf M N f hf
  have hlift : ∀ i : Fin t, ∃ (V : X.Opens) (_ : x ∈ V) (hVU : V ≤ U) (v : M.val.obj (op V)),
      (f.val.app (op V)).hom v = N.val.map (homOfLE hVU).op (c i) := by
    intro i
    have hcov := hs.imageSieve_mem (U := U) (c i)
    rw [Opens.mem_grothendieckTopology] at hcov
    obtain ⟨V, j, hj, hxV⟩ := hcov x hxU
    exact ⟨V, hxV, leOfHom j, hj⟩
  choose V hxV hVU v hv using hlift
  let W : X.Opens := (P ⊓ U) ⊓ ⨅ i, V i
  have hWV (i : Fin t) : W ≤ V i := inf_le_right.trans (iInf_le V i)
  have hx : x ∈ (⨅ i, V i : X.Opens) := by
    change x ∈ ((⨅ i, V i : X.Opens) : Set X)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr hxV
  exact ⟨W, ⟨⟨hxP, hxU⟩, hx⟩, inf_le_left.trans inf_le_left, inf_le_left.trans inf_le_right,
    fun i => M.val.map (homOfLE (hWV i)).op (v i),
    fun i => restrict_lift f (hVU i) (hWV i) (hv i)⟩

/-- Evaluation preserves the kernel, hence exactness at the first two terms. -/
lemma exact_sections (S : ShortComplex X.Modules) (hS : S.ShortExact) (V : X.Opens) :
    Function.Injective (S.f.val.app (op V)).hom ∧
      Function.Exact (S.f.val.app (op V)).hom (S.g.val.app (op V)).hom := by
  let ev : X.Modules ⥤ ModuleCat Γ(X, V) := SheafOfModules.evaluation X.ringCatSheaf (op V)
  have : PreservesFiniteLimits ev := inferInstanceAs
    (PreservesFiniteLimits (SheafOfModules.evaluation.{u} X.ringCatSheaf (op V)))
  have : ev.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  have : Mono S.f := hS.mono_f
  refine ⟨(ModuleCat.mono_iff_injective (ev.map S.f)).mp (ev.map_mono S.f), ?_⟩
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map ev)).mp
    (hS.exact.map_of_mono_of_preservesKernel ev hS.mono_f inferInstance)

/-- A basis of the kernel and any lifts of a basis of the quotient form a basis. -/
lemma basis_of_exact {R A B D : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup D] [Module R A] [Module R B] [Module R D] {r t : ℕ}
    {f : A →ₗ[R] B} {g : B →ₗ[R] D} (hf : Function.Injective f) (hfg : Function.Exact f g)
    (a : Module.Basis (Fin r) R A) (d : Module.Basis (Fin t) R D)
    (b : Fin t → B) (hb : ∀ i, g (b i) = d i) :
    ∃ e : Module.Basis (Fin (r + t)) R B,
      ∀ i, e i = Sum.elim (fun j => f (a j)) b (finSumFinEquiv.symm i) := by
  let s := d.constr R b
  have hs : g.comp s = LinearMap.id := by
    apply d.ext
    intro i
    change g (s (d i)) = d i
    rw [show s (d i) = b i from d.constr_basis R b i, hb]
  let e := (hfg.splitSurjectiveEquiv hf ⟨s, hs⟩).val.symm
  refine ⟨((a.prod d).reindex finSumFinEquiv).map e, fun i => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.reindex_apply, Module.Basis.prod_apply]
  cases finSumFinEquiv.symm i with
  | inl j =>
    change f (a j) + s 0 = f (a j)
    rw [map_zero, add_zero]
  | inr j =>
    change f 0 + s (d j) = b j
    rw [map_zero, zero_add]
    exact d.constr_basis R b j

end BundleExtension

variable {X : Scheme.{u}}

/-- Local freeness of specified rank is closed under extensions, with ranks adding. -/
theorem isLocallyFreeOfRank_of_shortExact (S : ShortComplex X.Modules) (hS : S.ShortExact)
    {r t : ℕ} (hA : IsLocallyFreeOfRank S.X₁ r) (hD : IsLocallyFreeOfRank S.X₃ t) :
    IsLocallyFreeOfRank S.X₂ (r + t) := by
  intro x
  obtain ⟨P, hxP, a, ha⟩ := hA x
  obtain ⟨U, hxU, d, hd⟩ := hD x
  have : Epi S.g := hS.epi_g
  obtain ⟨W, hxW, hWP, hWU, b, hb⟩ := BundleExtension.lift_family S.g d hxU hxP
  let left := fun j => (S.f.val.app (op W)).hom (S.X₁.val.map (homOfLE hWP).op (a j))
  refine ⟨W, hxW, fun i => Sum.elim left b (finSumFinEquiv.symm i), fun V hVW => ?_⟩
  obtain ⟨aV, haV⟩ := ha V (hVW.trans hWP)
  obtain ⟨dV, hdV⟩ := hd V (hVW.trans hWU)
  let bV := fun j => S.X₂.val.map (homOfLE hVW).op (b j)
  have hbV (j : Fin t) : (S.g.val.app (op V)).hom (bV j) = dV j :=
    (BundleExtension.restrict_lift S.g hWU hVW (hb j)).trans (hdV j).symm
  obtain ⟨hinj, hex⟩ := BundleExtension.exact_sections S hS V
  obtain ⟨e, he⟩ := BundleExtension.basis_of_exact (R := Γ(X, V))
    (f := (S.f.val.app (op V)).hom) (g := (S.g.val.app (op V)).hom) hinj hex aV dV bV hbV
  refine ⟨e, fun i => ?_⟩
  dsimp only
  rw [he i]
  cases finSumFinEquiv.symm i with
  | inl j =>
    change (S.f.val.app (op V)).hom (aV j) = S.X₂.val.map (homOfLE hVW).op (left j)
    rw [haV j]
    exact (congrArg (S.f.val.app (op V)).hom
      (S.X₁.val.map_comp_apply (homOfLE hWP).op (homOfLE hVW).op (a j))).trans
        (PresheafOfModules.naturality_apply S.f.val (homOfLE hVW).op _)
  | inr j => rfl

attribute [local instance] schemeHasDerivedCategory

/-- Concentration in degree zero with `H⁰` locally free of rank `r`, in the ambient
derived category of all sheaves of modules. -/
def IsPureVectorBundleOfRank (X : Scheme.{u}) (K : DerivedCategory X.Modules) (r : ℕ) : Prop :=
  (∀ i : ℤ, i ≠ 0 → IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj K)) ∧
    IsLocallyFreeOfRank ((DerivedCategory.homologyFunctor X.Modules 0).obj K) r

/-- In a distinguished triangle, pure vector bundle endpoints of ranks `r` and `t`
give a pure vector bundle middle term of rank `r + t`. -/
theorem isPureVectorBundleOfRank_of_distTriang (T : Triangle (DerivedCategory X.Modules))
    (hT : T ∈ distTriang _) {r t : ℕ}
    (h₁ : IsPureVectorBundleOfRank X T.obj₁ r) (h₃ : IsPureVectorBundleOfRank X T.obj₃ t) :
    IsPureVectorBundleOfRank X T.obj₂ (r + t) := by
  constructor
  · intro i hi
    exact (DerivedCategory.HomologySequence.exact₂ T hT i).isZero_X₂
      ((h₁.1 i hi).eq_of_src _ _) ((h₃.1 i hi).eq_of_tgt _ _)
  · refine isLocallyFreeOfRank_of_shortExact
      ((shortComplexOfDistTriangle T hT).map (DerivedCategory.homologyFunctor X.Modules 0))
      ?_ h₁.2 h₃.2
    exact {
      exact := DerivedCategory.HomologySequence.exact₂ T hT 0
      mono_f := (DerivedCategory.HomologySequence.exact₁ T hT (-1) 0).mono_g
        ((h₃.1 (-1) (by decide)).eq_of_src _ _)
      epi_g := (DerivedCategory.HomologySequence.exact₃ T hT 0 1).epi_f
        ((h₁.1 1 (by decide)).eq_of_tgt _ _)
    }

end E6Adjoint.Bundles
