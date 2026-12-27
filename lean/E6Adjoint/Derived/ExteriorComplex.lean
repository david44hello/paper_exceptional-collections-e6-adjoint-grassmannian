-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import E6Adjoint.Derived.ComplexFiltration
public import E6Adjoint.Derived.ReflectFiltration
public import E6Adjoint.Derived.GradedLayers
public import E6Adjoint.Derived.KoszulTransfer

@[expose] public section

/-!
# Reading exterior-power complexes in a full triangulated subcategory

The input describes the terms of a bounded cochain complex and its derived
value. The filtration is constructed from the complex. Each cochain degree
has the prescribed shift, regardless of the order of labels in the table.
-/

open CategoryTheory CategoryTheory.Limits Pretriangulated
open E6Adjoint.Triangulated E6Adjoint.TriangulatedCalculus
open E6Adjoint.Derived.ComplexFiltration
open scoped ZeroObject

noncomputable section
namespace E6Adjoint.ExteriorComplex

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {α : Type*}

def block (S : α → C) (L : List α) : C := KoszulTransfer.directSum (L.map S)

theorem split_block (S : α → C) (L : List α) : IsSplitLayer S L (block S L) := by
  induction L with
  | nil => exact ⟨.nil (isZero_zero _), by simp⟩
  | cons x xs ih => exact ih.biprod_cons x

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

/-- The bounds `[-n,n]` of the exterior complex. -/
def positions (n : ℕ) := List.range ((n : ℤ) + 1 - (-(n : ℤ))).toNat

def degree (n i : ℕ) : ℤ := -(n : ℤ) + i

/-- Sheaf-level input. The terms are the Schur summands of the prescribed
multiset, distributed over the actual degrees of K. Its derived value is
the stated direct sum in degree zero. -/
def Model (F : C ⥤ DerivedCategory A) (S : α → C)
    (n : ℕ) (terms coh : List α) : Prop :=
  ∃ (K : CochainComplex A ℤ) (layers : ℕ → List α),
    (∀ j, j < -(n : ℤ) ∨ (n : ℤ) < j → IsZero (K.X j)) ∧
    ((positions n).flatMap layers).Perm terms ∧
    (∀ i ∈ positions n, Nonempty ((DerivedCategory.singleFunctor A 0).obj (K.X (degree n i)) ≅
      F.obj (block S (layers i)))) ∧
    Nonempty (DerivedCategory.Q.obj K ≅ F.obj (block S coh))

variable {F : C ⥤ DerivedCategory A} [F.Full] [F.Faithful] [F.Additive] [F.CommShift ℤ]
  [F.IsTriangulated] {S : α → C} {n : ℕ} {terms coh : List α}

def graded (S : α → C) (n : ℕ) (layers : ℕ → List α) (i : ℕ) : C :=
  (block S (layers i))⟦-degree n i⟧

theorem Model.filtration (h : Model F S n terms coh) :
    ∃ layers : ℕ → List α, ((positions n).flatMap layers).Perm terms ∧
      HasFiniteFiltration (block S coh) ((positions n).map (graded S n layers)) := by
  obtain ⟨K, layers, hb, hp, hterms, ⟨e⟩⟩ := h
  have hf := (hasFiniteFiltration_of_isZero K (-(n : ℤ)) n hb).ofIso e
  refine ⟨layers, hp, HasFiniteFiltration.reflectExact F
    (H := fun i => shiftedTerm K (degree n i)) ?_ hf⟩
  intro i hi
  obtain ⟨u⟩ := hterms i hi
  exact ⟨(shiftFunctor _ (-degree n i)).mapIso u ≪≫
    ((F.commShiftIso (-degree n i)).app (block S (layers i))).symm⟩

variable {P : ObjectProperty C} [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]

/-- Rule R1.2: first assemble the complex from its terms and then
project to the requested summand of the cohomology. -/
theorem Model.forward (h : Model F S n terms coh) (hP : RightAdmissibleData P)
    (known : ∀ q ∈ terms, P (S q)) {w : α} (hw : w ∈ coh) : P (S w) := by
  obtain ⟨layers, hp, hf⟩ := h.filtration
  obtain ⟨s, r, hsr⟩ := (split_block S coh).retract w hw
  apply mem_of_retract_of_rightAdmissible hP s r hsr
  refine mem_of_hasFiniteFiltration hf fun X hX => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hX
  exact P.le_shift _ _ ((split_block S (layers i)).mem fun q hq =>
    known q (hp.mem_iff.mp (List.mem_flatMap.mpr ⟨i, hi, hq⟩)))

/-- Rule R2: the unknown summand occurs once, either in the derived
value or in a single term. In the latter case recover that term by
rotating the appropriate distinguished triangle and undo its shift. -/
theorem Model.oneMissing [DecidableEq α] (h : Model F S n terms coh)
    (hP : RightAdmissibleData P) {w : α} (hc : (terms ++ coh).count w = 1)
    (known : ∀ q ∈ terms ++ coh, q ≠ w → P (S q)) : P (S w) := by
  rw [List.count_append] at hc
  by_cases hw : w ∈ coh
  · have hpos := List.count_pos_iff.mpr hw
    have hz : terms.count w = 0 := by omega
    exact h.forward hP (fun q hq => known q (List.mem_append_left _ hq)
      (fun he => List.count_eq_zero.mp hz (he ▸ hq))) hw
  have hcoh := (split_block S coh).mem fun q hq =>
    known q (List.mem_append_right _ hq) (fun he => hw (he ▸ hq))
  obtain ⟨layers, hp, hf⟩ := h.filtration
  have hzero := List.count_eq_zero.mpr hw
  have hwt : w ∈ terms := List.count_pos_iff.mp (by omega)
  obtain ⟨i, hi, hiw⟩ := List.mem_flatMap.mp (hp.mem_iff.mpr hwt)
  have hperm := List.perm_cons_erase hi
  let rest := (positions n).erase i
  have hsplit : terms.Perm (layers i ++ rest.flatMap layers) := by
    exact hp.symm.trans ((hperm.map layers).flatten.trans (by
      simp only [List.map_cons, List.flatten_cons, List.flatMap_def, rest]; exact List.Perm.refl _))
  have hcount := hsplit.count_eq w
  rw [List.count_append] at hcount
  have hpos := List.count_pos_iff.mpr hiw
  have hz : (rest.flatMap layers).count w = 0 := by omega
  have hpiece : P (graded S n layers i) := by
    refine hf.mem_of_perm_cons hcoh (hperm.symm.map (graded S n layers)) ?_
    intro X hX
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hX
    refine P.le_shift _ _ ((split_block S (layers j)).mem fun q hq => ?_)
    have hrest : q ∈ rest.flatMap layers := List.mem_flatMap.mpr ⟨j, hj, hq⟩
    exact known q (List.mem_append_left _ (hsplit.mem_iff.mpr (List.mem_append_right _ hrest)))
      (fun he => List.count_eq_zero.mp hz (he ▸ hrest))
  have hblock : P (block S (layers i)) :=
    P.prop_of_iso ((shiftFunctorCompIsoId C (-degree n i) (degree n i) (by omega)).app _)
      (P.le_shift (degree n i) _ hpiece)
  obtain ⟨s, r, hsr⟩ := (split_block S (layers i)).retract w hiw
  exact mem_of_retract_of_rightAdmissible hP s r hsr hblock

end E6Adjoint.ExteriorComplex
