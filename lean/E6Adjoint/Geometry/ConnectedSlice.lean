-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import E6Adjoint.Foundations.GluedVectorBundle
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

/-!
# Connectedness test for a closed orbit

A scheme with a one-dimensional algebra of global sections over a field
is connected. Glue zero and one on a hypothetical clopen partition.
The resulting global scalar cannot restrict to both values.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace E6Adjoint.Geometry

universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}}

private theorem sections_nontrivial {U : Y.Opens} {x : Y} (h : x ∈ U) :
    Nontrivial Γ(Y, U) := by
  have f := (Y.presheaf.germ U x h).hom
  exact f.domain_nontrivial

private theorem glue_on_clopens (U V : Y.Opens)
    (disj : U ⊓ V = ⊥) (cover : U ⊔ V = ⊤) :
    ∃ s : Γ(Y, ⊤), Y.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op s = 0 ∧
      Y.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op s = 1 := by
  let W : Bool → Y.Opens := fun i => if i then V else U
  let sections : ∀ i, Γ(Y, W i) := fun i => if i then 1 else 0
  have hcov : (⊤ : Y.Opens) ≤ iSup W := by
    rw [← cover]
    exact sup_le (le_iSup W false) (le_iSup W true)
  have htriv : Subsingleton Γ(Y, U ⊓ V) := by rw [disj]; infer_instance
  have htriv' : Subsingleton Γ(Y, V ⊓ U) := by rw [inf_comm, disj]; infer_instance
  have compat : TopCat.Presheaf.IsCompatible Y.presheaf W sections := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact @Subsingleton.elim _ htriv _ _
    · exact @Subsingleton.elim _ htriv' _ _
    · rfl
  obtain ⟨s, hs, _⟩ := TopCat.Sheaf.existsUnique_gluing'.{u} Y.sheaf W ⊤
    (fun _ => homOfLE le_top) hcov sections compat
  exact ⟨s, hs false, hs true⟩

theorem connected_of_global_sections [Algebra k Γ(Y, ⊤)] (e : Γ(Y, ⊤) ≃ₗ[k] k) :
    ConnectedSpace Y := by
  have hf : Module.finrank k Γ(Y, ⊤) = 1 := e.finrank_eq.trans (Module.finrank_self k)
  have hbij := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hf
  have hnt : Nontrivial Γ(Y, ⊤) := e.symm.injective.nontrivial
  rw [connectedSpace_iff_clopen]
  constructor
  · by_contra! he
    have ht : (⊤ : Y.Opens) = ⊥ := by ext x; exact isEmptyElim x
    have ht' : Subsingleton Γ(Y, ⊤) := by rw [ht]; infer_instance
    exact zero_ne_one (Subsingleton.elim (0 : Γ(Y, ⊤)) 1)
  intro s hs
  by_cases h : s = ∅
  · exact Or.inl h
  right
  by_contra h'
  obtain ⟨x,hx⟩ := Set.ne_empty_iff_nonempty.mp h
  obtain ⟨y,hy⟩ := Set.nonempty_compl.mpr h'
  let U : Y.Opens := ⟨s, hs.2⟩
  let V : Y.Opens := ⟨sᶜ, hs.1.isOpen_compl⟩
  have hnU : Nontrivial Γ(Y, U) := sections_nontrivial (x := x) hx
  have hnV : Nontrivial Γ(Y, V) := sections_nontrivial (x := y) hy
  obtain ⟨w,hU,hV⟩ := glue_on_clopens U V
    (by ext z; change (z ∈ s ∧ z ∉ s) ↔ False; simp)
    (by ext z; change (z ∈ s ∨ z ∉ s) ↔ True; exact iff_true_intro (Classical.em _))
  obtain ⟨a, rfl⟩ := hbij.surjective w
  let r := (Y.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom.comp (algebraMap k Γ(Y,⊤))
  have ha : a = 0 := r.injective (hU.trans (map_zero r).symm)
  rw [ha, map_zero, map_zero] at hV
  exact zero_ne_one hV

/-- The nonempty orbit, known to be open and closed in the slice, fills it. -/
theorem orbit_isIso {F : Scheme.{u}} [Nonempty F] (j : F ⟶ Y) [IsOpenImmersion j]
    (hclosed : IsClosed (Set.range j)) [Algebra k Γ(Y, ⊤)] (e : Γ(Y, ⊤) ≃ₗ[k] k) :
    IsIso j := by
  have h : IsClopen (Set.range j) := ⟨hclosed, j.opensRange.isOpen⟩
  have hall := (connectedSpace_iff_clopen.mp (connected_of_global_sections e)).2 _ h
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  exact Opens.ext (hall.resolve_left (Set.range_nonempty j).ne_empty)

/-- The identity orbit on the spectrum of any field passes the criterion. -/
theorem field_orbit (k : Type u) [Field k] : IsIso (𝟙 (Spec (.of k))) := by
  let X := Spec (.of k)
  let i := Scheme.ΓSpecIso (.of k)
  let : Algebra k Γ(X, ⊤) := i.inv.hom.toAlgebra
  let e : Γ(X, ⊤) ≃ₗ[k] k :=
    { toFun := i.hom
      invFun := i.inv
      left_inv := fun a => by change i.inv (i.hom a) = a; simp
      right_inv := fun a => by change i.hom (i.inv a) = a; simp
      map_add' := fun a b => map_add i.hom.hom a b
      map_smul' := fun c a => by
        rw [Algebra.smul_def]
        change i.hom (i.inv c * a) = c * i.hom a
        rw [map_mul]
        simp }
  exact orbit_isIso (𝟙 X) (by simp) e

end E6Adjoint.Geometry
