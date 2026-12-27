-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 1.00. Membership from split graded layers in a finite filtration.
module

public import E6Adjoint.Foundations.TriangulatedCalculus

@[expose] public section

/-!
# Membership from split graded layers

A filtration of `V` has one block per layer. Inside each block we use two
facts separately. Membership of all constituents implies membership of the
block by its filtration. Membership of the block implies membership of each
constituent by its retraction and right admissibility.
-/

open CategoryTheory CategoryTheory.Limits Pretriangulated
open E6Adjoint.Triangulated

namespace E6Adjoint.TriangulatedCalculus

variable {α C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A block filtered by its constituents, each of which is a retract of it. -/
structure IsSplitLayer (obj : α → C) (layer : List α) (block : C) : Prop where
  filtration : HasFiniteFiltration block (layer.map obj)
  retract : ∀ w ∈ layer, ∃ (s : obj w ⟶ block) (r : block ⟶ obj w), s ≫ r = 𝟙 (obj w)

/-- The list `order` records the layers in the actual filtration order.
The supplied list `L` can enumerate them in any order, with multiplicities. -/
def HasGradedLayers (obj : α → C) (V : C) (L : List (List α)) : Prop :=
  ∃ (blocks : List C) (order : List (List α)),
    HasFiniteFiltration V blocks ∧ order.Perm L ∧ List.Forall₂ (IsSplitLayer obj) order blocks

variable {obj : α → C} {V X : C} {L : List (List α)} {layer : List α} {w : α}
  {P : ObjectProperty C} [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]

/-- A single constituent forms a split layer. -/
lemma IsSplitLayer.singleton (obj : α → C) (w : α) : IsSplitLayer obj [w] (obj w) where
  filtration := HasFiniteFiltration.singleton _
  retract q hq := by
    obtain rfl := List.mem_singleton.mp hq
    exact ⟨𝟙 _, 𝟙 _, Category.id_comp _⟩

/-- Adding a summand on the right puts it first in the quotient list. -/
lemma IsSplitLayer.biprod_cons (h : IsSplitLayer obj layer X) (w : α) :
    IsSplitLayer obj (w :: layer) (X ⊞ obj w) where
  filtration := .cons _ (binaryBiproductTriangle_distinguished X (obj w)) rfl rfl rfl h.filtration
  retract q hq := by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩
    obtain ⟨s, r, hsr⟩ := h.retract q hq
    exact ⟨s ≫ biprod.inl, biprod.fst ≫ r, by simp [hsr]⟩

/-- Recover one graded piece specified by a permutation. The filtration
itself stays in its original order, even when two pieces coincide. -/
lemma HasFiniteFiltration.mem_of_perm_cons {grs rest : List C}
    (hF : HasFiniteFiltration V grs) (hV : P V) (hp : (X :: rest).Perm grs)
    (hRest : ∀ Y ∈ rest, P Y) : P X := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hp.mem_iff.mp List.mem_cons_self)
  have hrem := (hp.trans (List.getElem_cons_eraseIdx_perm hi).symm).cons_inv
  refine mem_of_single_missing_piece hF hV ⟨i, hi⟩ fun j hj => hRest _ (hrem.mem_iff.mpr ?_)
  exact List.mem_eraseIdx_iff_getElem.mpr ⟨j.val, j.isLt, fun e => hj (Fin.ext e), rfl⟩

/-- Membership passes from the constituents of a layer to its block. -/
lemma IsSplitLayer.mem (h : IsSplitLayer obj layer X) (hAll : ∀ q ∈ layer, P (obj q)) :
    P X := by
  refine mem_of_hasFiniteFiltration h.filtration fun Y hY => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hY
  exact hAll q hq

namespace HasGradedLayers

/-- Any ordinary filtration gives a filtration with singleton layers. -/
theorem of_singletons {weights : List α} (hF : HasFiniteFiltration V (weights.map obj)) :
    HasGradedLayers obj V (weights.map fun q => [q]) := by
  refine ⟨_, _, hF, List.Perm.refl _, ?_⟩
  clear hF
  induction weights with
  | nil => exact .nil
  | cons q _ ih => exact .cons (.singleton obj q) ih

/-- Isolate one layer when every constituent outside it is known.
Only this layer's retractions are needed. -/
theorem mem_of_layer (h : HasGradedLayers obj V L) (hP : RightAdmissibleData P)
    (hV : P V) {rest : List (List α)} (hp : L.Perm (layer :: rest))
    (hRest : ∀ q ∈ rest.flatten, P (obj q)) (hw : w ∈ layer) : P (obj w) := by
  obtain ⟨blocks, order, hF, hOrder, hSplit⟩ := h
  obtain ⟨aligned, hAligned, hPerm⟩ :=
    List.perm_comp_forall₂ (hOrder.trans hp).symm hSplit
  obtain ⟨X, tail, hX, hTail, rfl⟩ := List.forall₂_cons_left_iff.mp hAligned
  obtain ⟨s, r, hsr⟩ := hX.retract w hw
  refine mem_of_retract_of_rightAdmissible hP s r hsr (hF.mem_of_perm_cons hV hPerm ?_)
  intro Y hY
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hY
  have hj : i < rest.length := by rwa [hTail.length_eq]
  exact (hTail.get hj hi).mem fun q hq =>
    hRest q (List.mem_flatten.mpr ⟨_, List.getElem_mem hj, hq⟩)

/-- A weight of multiplicity one belongs to the unique layer containing it.
Every other layer can be assembled from the known weights. -/
theorem mem_of_count_eq_one [BEq α] [LawfulBEq α] (h : HasGradedLayers obj V L)
    (hP : RightAdmissibleData P) (hV : P V) (hCount : L.flatten.count w = 1)
    (hOthers : ∀ q ∈ L.flatten, q ≠ w → P (obj q)) : P (obj w) := by
  have hw : w ∈ L.flatten := List.count_pos_iff.mp (by omega)
  obtain ⟨layer, hLayer, hwLayer⟩ := List.mem_flatten.mp hw
  have hp := List.perm_cons_erase hLayer
  rw [hp.flatten.count_eq w, List.flatten_cons, List.count_append] at hCount
  have hpos := List.count_pos_iff.mpr hwLayer
  have hzero : (L.erase layer).flatten.count w = 0 := by omega
  refine h.mem_of_layer hP hV hp ?_ hwLayer
  intro q hq
  apply hOthers q
  · exact hp.flatten.mem_iff.mpr (List.mem_append_right layer hq)
  · rintro rfl
    exact List.count_eq_zero.mp hzero hq

/-- For three layers it suffices to know the two outer layers. There is no
multiplicity condition on the chosen constituent of the middle layer. -/
theorem mem_middle {upper middle lower : List α}
    (h : HasGradedLayers obj V [upper, middle, lower]) (hP : RightAdmissibleData P)
    (hV : P V) (hOuter : ∀ q ∈ upper ++ lower, P (obj q)) (hw : w ∈ middle) :
    P (obj w) :=
  h.mem_of_layer hP hV (List.Perm.swap middle upper [lower]) (by simpa using hOuter) hw

end HasGradedLayers

-- Three nonempty layers listed in reverse filtration order. The middle
-- weight occurs twice, so we use the retraction from its entire block.
example (obj : α → C) (x y z : α) (hP : RightAdmissibleData P)
    (hV : P ((obj z ⊞ (obj y ⊞ obj y)) ⊞ obj x)) (hx : P (obj x)) (hz : P (obj z)) :
    P (obj y) := by
  let M := obj y ⊞ obj y
  have h : HasGradedLayers obj ((obj z ⊞ M) ⊞ obj x) [[z], [y, y], [x]] := by
    refine ⟨[obj x, M, obj z], [[x], [y, y], [z]], ?_, ?_, ?_⟩
    · exact .cons _ (binaryBiproductTriangle_distinguished (obj z ⊞ M) (obj x)) rfl rfl rfl
        (.cons _ (binaryBiproductTriangle_distinguished (obj z) M) rfl rfl rfl (.singleton _))
    · exact List.reverse_perm [[z], [y, y], [x]]
    · exact .cons (.singleton obj x) (.cons ((IsSplitLayer.singleton obj y).biprod_cons y)
        (.cons (.singleton obj z) .nil))
  exact h.mem_middle hP hV (by simpa using And.intro hz hx) List.mem_cons_self

-- For a flat filtration, singleton layers recover the original count test.
example [DecidableEq α] {weights : List α} (hF : HasFiniteFiltration V (weights.map obj))
    (hP : RightAdmissibleData P) (hV : P V) (hc : weights.count w = 1)
    (ho : ∀ q ∈ weights, q ≠ w → P (obj q)) : P (obj w) :=
  (HasGradedLayers.of_singletons hF).mem_of_count_eq_one hP hV
    (by simpa only [← List.flatMap_def, List.flatMap_singleton'] using hc)
    (by simpa only [← List.flatMap_def, List.flatMap_singleton'] using ho)

end E6Adjoint.TriangulatedCalculus
