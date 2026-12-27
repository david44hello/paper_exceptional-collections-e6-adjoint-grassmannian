-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 0.01. The line bundle associated to a trivial representation.
module

public import E6Adjoint.Foundations.GroupSchemeHomogeneous

@[expose] public section

/-!
# The trivial homogeneous line bundle

For a rank-one cocycle with identity transition matrices on any open cover,
restricting a function to the charts defines a morphism from the structure
sheaf. Unique gluing makes this morphism an isomorphism on every open.
Evaluating the trivial representation gives precisely such a cocycle.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace E6Adjoint.Bundles.CocycleData

variable {X : Scheme.{u}} (C : CocycleData X 1) (hg : ∀ i j, C.g i j = 1)

/-- The local coordinates of a function in the trivial frames. -/
def trivialLineSection (W : X.Opens) (t : Γ(X, W)) : Section C W where
  sec i _ := res (inf_le_left : W ⊓ C.U i ≤ W) t
  compat i j a := by
    rw [Subsingleton.elim a 0]
    simp only [hg, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
      Matrix.one_apply_eq, map_one, one_mul, res_comp]

/-- There is a unique function with the given chart coordinates. -/
lemma trivialLineSection_bijective (W : X.Opens) :
    Function.Bijective (C.trivialLineSection hg W) := by
  rw [Function.bijective_iff_existsUnique]
  intro s
  have cover : W ≤ ⨆ i, W ⊓ C.U i := by rw [← inf_iSup_eq, C.cover]; simp
  have compat : TopCat.Presheaf.IsCompatible X.presheaf (fun i => W ⊓ C.U i)
      (fun i => s.sec i 0) := by
    intro i j
    have h := s.compat i j 0
    simp only [hg, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
      Matrix.one_apply_eq, map_one, one_mul] at h
    have hle : (W ⊓ C.U i) ⊓ (W ⊓ C.U j) ≤ W ⊓ C.U i ⊓ C.U j :=
      le_inf inf_le_left (inf_le_right.trans inf_le_right)
    have h' := congrArg (res hle) h
    rw [res_comp, res_comp] at h'
    exact h'
  obtain ⟨t, ht, uniq⟩ := X.sheaf.existsUnique_gluing' (fun i => W ⊓ C.U i) W
    (fun _ => homOfLE inf_le_left) cover (fun i => s.sec i 0) compat
  refine ⟨t, ?_, ?_⟩
  · apply Section.ext
    funext i a
    fin_cases a
    exact ht i
  · intro t' ht'
    exact uniq t' (fun i => congrArg (fun v : Section C W => v.sec i 0) ht')

/-- Restriction to the charts as a morphism of sheaves of modules. -/
def trivialLineHom : structureSheaf X ⟶ C.gluedVectorBundle :=
  ⟨⟨fun W => ModuleCat.ofHom
    { toFun := C.trivialLineSection hg W.unop
      map_add' := fun s t => by
        apply Section.ext
        funext i a
        exact map_add (res inf_le_left) s t
      map_smul' := fun c s => by
        apply Section.ext
        funext i a
        exact map_mul (res inf_le_left) c s },
    fun {W V} f => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      change Γ(X, W.unop) at s
      apply Section.ext
      funext i a
      change res inf_le_left (res (leOfHom f.unop) s) =
        res (inf_le_inf_right (C.U i) (leOfHom f.unop)) (res inf_le_left s)
      rw [res_comp, res_comp]⟩⟩

/-- Identity transitions trivialize a glued line bundle on any cover. -/
def gluedLineIsoStructureSheaf : C.gluedVectorBundle ≅ structureSheaf X := by
  have : IsIso (C.trivialLineHom hg) := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro W
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (C.trivialLineSection_bijective hg W)
  exact (asIso (C.trivialLineHom hg)).symm

end E6Adjoint.Bundles.CocycleData

namespace E6Adjoint.GroupScheme

open E6Adjoint.Bundles

variable {k : Type u} [CommRing k] {P G : AffineGroupScheme k}

/-- A trivial one-dimensional representation gives the structure sheaf for
every principal bundle, with no condition on its transition functions. -/
def PrincipalBundle.assocLineIsoStructureSheaf {S : Scheme.{u}} {toBase : S ⟶ Spec (.of k)}
    (B : PrincipalBundle P S toBase) (W : AlgebraicRep P 1) (hW : W.mat = 1) :
    B.assocVectorBundle W ≅ structureSheaf S := by
  apply (B.assocCocycle W).gluedLineIsoStructureSheaf
  intro i j
  let _ := sectionAlgebra toBase (B.U i ⊓ B.U j)
  change W.eval (B.g i j) = 1
  rw [AlgebraicRep.eval, hW]
  ext a b
  rw [Subsingleton.elim b a, Matrix.map_apply, Matrix.one_apply_eq, map_one, Matrix.one_apply_eq]

/-- The homogeneous line associated to the trivial action is the structure sheaf. -/
def homogeneousVectorBundleIsoStructureSheaf (Q : HomogeneousQuotient P G)
    (W : AlgebraicRep P 1) (hW : W.mat = 1) :
    homogeneousVectorBundle Q W ≅ structureSheaf Q.X :=
  Q.principal.assocLineIsoStructureSheaf W hW

/-- The weight-zero character of the multiplicative group over the rational point. -/
def GmWeightZeroIsoSpecQ :
    (PrincipalBundle.trivial (GmGroupScheme ℚ) (Spec (.of ℚ)) (𝟙 _)).assocVectorBundle
      (AlgebraicRep.GmWeightChar ℚ 0) ≅ structureSheaf (Spec (.of ℚ)) := by
  apply PrincipalBundle.assocLineIsoStructureSheaf
  ext a b
  rw [Subsingleton.elim b a, Matrix.one_apply_eq]
  exact LaurentPolynomial.T_zero

end E6Adjoint.GroupScheme
