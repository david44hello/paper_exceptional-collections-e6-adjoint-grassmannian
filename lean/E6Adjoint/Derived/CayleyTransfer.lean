-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 1.00. Proposition 4.2 from a filtration on the correspondence and relative BBW on one branch.
module

public import E6Adjoint.Foundations.TriangulatedCalculus
public import E6Adjoint.Combinatorics.Proofs.CayleyAndMonadEnd

@[expose] public section

/-!
# Proposition 4.2. Exact functors and the Cayley transfer

The grading list starts at the outermost quotient. An exact functor preserves this
order. A zero quotient can be removed because the first arrow of its triangle
is an isomorphism. A nonzero quotient can be replaced by an isomorphic object.

`postnikov` gives the exact surviving list for any finite input filtration.
`cayleyPostnikov` relates this to the branch table, retaining degrees until
multiplicities are counted. `activate` and `singleMissing` yield the two deductions.
`checkedRow` specializes them to Appendix A using the hypotheses in `Inputs`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Pretriangulated
open E6Adjoint.Triangulated E6Adjoint.TriangulatedCalculus

namespace E6Adjoint.TriangulatedCalculus.HasFiniteFiltration

variable {C D : Type*}
  [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Category D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Apply an exact functor to each triangle, including the terminal zero object. -/
theorem mapExact {X : C} {gr : List C} (h : HasFiniteFiltration X gr)
    (F : C ⥤ D) [F.Additive] [F.CommShift ℤ] [F.IsTriangulated] :
    HasFiniteFiltration (F.obj X) (gr.map F.obj) := by
  induction h with
  | nil hz => exact .nil (F.map_isZero hz)
  | cons T hT h₁ h₂ h₃ _ ih =>
    subst h₁ h₂ h₃
    exact .cons (F.mapTriangle.obj T) (F.map_distinguished T hT) rfl rfl rfl ih

/-- Transport the middle term and the quotient of one filtration step. -/
theorem extendIso {X g : D} {gr : List D} (T : Triangle D) (hT : T ∈ distTriang D)
    (e : T.obj₂ ≅ X) (f : T.obj₃ ≅ g) (h : HasFiniteFiltration T.obj₁ gr) :
    HasFiniteFiltration X (g :: gr) := by
  let U := Triangle.mk (T.mor₁ ≫ e.hom) (e.inv ≫ T.mor₂ ≫ f.hom) (f.inv ≫ T.mor₃)
  have i : T ≅ U :=
    Triangle.isoMk T U (Iso.refl _) e f (by simp [U]) (by simp [U]) (by simp [U])
  exact .cons U ((distinguished_iff_of_iso i).mp hT) rfl rfl rfl h

/-- Transport the filtered object without changing any quotient. -/
theorem ofIso {X Y : D} {gr : List D} (h : HasFiniteFiltration Y gr) (e : Y ≅ X) :
    HasFiniteFiltration X gr := by
  cases h with
  | nil hz => exact .nil (hz.of_iso e.symm)
  | cons T hT h₁ h₂ h₃ hY =>
    subst h₁ h₂ h₃
    exact extendIso T hT e (Iso.refl _) hY

/-- Remove a step with a vanishing graded object. -/
theorem skipZero {gr : List D} (T : Triangle D) (hT : T ∈ distTriang D)
    (hz : IsZero T.obj₃) (h : HasFiniteFiltration T.obj₁ gr) :
    HasFiniteFiltration T.obj₂ gr := by
  have : IsIso T.mor₁ := (T.isZero₃_iff_isIso₁ hT).mp hz
  exact h.ofIso (asIso T.mor₁)

end E6Adjoint.TriangulatedCalculus.HasFiniteFiltration

open E6Adjoint.Combinatorics

namespace E6Adjoint.CayleyTransfer

/-- Both correspondences are indexed in the P₁ chart. For P₆ conjugate by σ. -/
def orient (p : ℕ) (w : Wt) : Wt := if p = 1 then w else sigma w

/-- The computational label keeps the cohomological degree. `Single` excludes
fuel exhaustion, which `relBBW_total` proves impossible on the Cayley inputs. -/
def label (p : ℕ) : BBW → Option (Wt × ℕ)
  | .regular d w => some (orient p w, d)
  | _ => none

/-- A surviving label carries the dominance proof needed to form the bundle. -/
abbrev Row (Dom : Wt → Prop) := {w // Dom w} × ℕ

variable {Dom : Wt → Prop}

def weight (r : Row Dom) : Wt := r.1.val

def forgetProof (r : Row Dom) : Wt × ℕ := (weight r, r.2)

variable {D : Type*} [Category D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Relative BBW for the image of *one* irreducible on the correspondence. -/
def Single (p : ℕ) (S : ∀ w, Dom w → D) (Y : D) : BBW → Prop
  | .singular => IsZero Y
  | .regular d w => ∃ hw : Dom (orient p w), Nonempty (Y ≅ (S (orient p w) hw)⟦-(d : ℤ)⟧)
  | .outOfFuel => False

def graded (S : ∀ w, Dom w → D) (r : Row Dom) : D := (S (weight r) r.1.property)⟦-(r.2 : ℤ)⟧

variable {p : ℕ} {S : ∀ w, Dom w → D}

/-- Keep the precise order of regular branches and their degrees. This works for
any finite list, including the empty list and lists with repeated labels. -/
theorem relabel {α : Type*} {Y : α → D} {bott : α → BBW} {L : List α} {X : D}
    (hF : HasFiniteFiltration X (L.map Y))
    (hB : ∀ ν ∈ L, Single p S (Y ν) (bott ν)) :
    ∃ rows : List (Row Dom),
      rows.map forgetProof = L.filterMap (fun ν => label p (bott ν)) ∧
      HasFiniteFiltration X (rows.map (graded S)) := by
  induction L generalizing X with
  | nil => exact ⟨[], rfl, hF⟩
  | cons ν L ih =>
    have hν := hB ν List.mem_cons_self
    cases hF with
    | cons T hT h₁ h₂ h₃ hY =>
      subst h₁ h₂
      rw [← h₃] at hν
      obtain ⟨rows, he, hf⟩ := ih hY fun μ hμ => hB μ (List.mem_cons_of_mem _ hμ)
      cases hb : bott ν with
      | singular =>
        rw [hb] at hν
        exact ⟨rows, by simp [he, hb, label], HasFiniteFiltration.skipZero T hT hν hf⟩
      | regular d w =>
        rw [hb] at hν
        obtain ⟨hw, ⟨e⟩⟩ := hν
        refine ⟨(⟨orient p w, hw⟩, d) :: rows, ?_,
          HasFiniteFiltration.extendIso T hT (Iso.refl _) e hf⟩
        simp [he, hb, label, forgetProof, weight]
      | outOfFuel =>
        rw [hb] at hν
        exact False.elim hν

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The Postnikov deduction of Proposition 4.2 for an arbitrary finite input
filtration. Apply this to the exact twisted pushforward on the flag variety. -/
theorem postnikov (G : C ⥤ D) [G.Additive] [G.CommShift ℤ] [G.IsTriangulated]
    {α : Type*} {branch : α → C} {bott : α → BBW} {L : List α} {X : C}
    (hF : HasFiniteFiltration X (L.map branch))
    (hB : ∀ ν ∈ L, Single p S (G.obj (branch ν)) (bott ν)) :
    ∃ rows : List (Row Dom),
      rows.map forgetProof = L.filterMap (fun ν => label p (bott ν)) ∧
      HasFiniteFiltration (G.obj X) (rows.map (graded S)) := by
  have h := hF.mapExact G
  rw [List.map_map] at h
  exact relabel (Y := G.obj ∘ branch) h hB

variable {𝒯 : ObjectProperty D} [𝒯.IsTriangulated] [𝒯.IsClosedUnderIsomorphisms]

/-- The unshifted bundle of this weight belongs to the subcategory. -/
def Known (𝒯 : ObjectProperty D) (S : ∀ w, Dom w → D) (w : Wt) : Prop :=
  ∃ hw : Dom w, 𝒯 (S w hw)

theorem memOfRows {rows : List (Row Dom)} {X : D}
    (hF : HasFiniteFiltration X (rows.map (graded S)))
    (hAll : ∀ q ∈ rows.map weight, Known 𝒯 S q) : 𝒯 X := by
  refine mem_of_hasFiniteFiltration hF fun g hg => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
  obtain ⟨_, h⟩ := hAll _ (List.mem_map_of_mem hr)
  exact 𝒯.le_shift _ _ h

/-- Recover a single missing weight. The count ignores the degree, so two
occurrences in different degrees cannot qualify as a single missing term. -/
theorem memOfOne {rows : List (Row Dom)} {X : D} {w : Wt} (hw : Dom w)
    (hF : HasFiniteFiltration X (rows.map (graded S))) (hX : 𝒯 X)
    (hc : (rows.map weight).count w = 1)
    (hRest : ∀ q ∈ rows.map weight, q ≠ w → Known 𝒯 S q) : 𝒯 (S w hw) := by
  induction rows generalizing X with
  | nil => simp at hc
  | cons r rows ih =>
    rw [List.map_cons] at hc hRest
    cases hF with
    | cons T hT h₁ h₂ h₃ hY =>
      subst h₁ h₂
      by_cases hr : weight r = w
      · subst w
        simp only [List.count_cons_self, Nat.add_eq_right] at hc
        have hn : weight r ∉ rows.map weight := List.count_eq_zero.mp hc
        have hy : 𝒯 T.obj₁ := memOfRows hY fun q hq =>
          hRest q (List.mem_cons_of_mem _ hq) fun he => hn (he ▸ hq)
        have hg : 𝒯 T.obj₃ := prop_of_distTriang T.rotate (rot_of_distTriang T hT)
          hX (𝒯.le_shift 1 _ hy)
        rw [h₃] at hg
        exact 𝒯.prop_of_iso
          ((shiftFunctorCompIsoId D (-(r.2 : ℤ)) (r.2 : ℤ) (neg_add_cancel _)).app _)
          (𝒯.le_shift _ _ hg)
      · rw [List.count_cons_of_ne hr] at hc
        obtain ⟨_, ht⟩ := hRest _ List.mem_cons_self hr
        have hg : 𝒯 T.obj₃ := h₃.symm ▸ (show 𝒯 (graded S r) from 𝒯.le_shift _ _ ht)
        have hy : 𝒯 T.obj₁ := prop_of_distTriang T.invRotate (inv_rot_of_distTriang T hT)
          (𝒯.le_shift (-1) _ hg) hX
        exact ih hY hy hc fun q hq => hRest q (List.mem_cons_of_mem _ hq)

/-! ## The branch table, its multiplicities, and the σ-mirror -/

/-- P₁-chart Levi dominance. The two central coordinates are unrestricted. -/
def A4Dominant (ν : Wt) : Prop := 0 ≤ ν 2 ∧ 0 ≤ ν 3 ∧ 0 ≤ ν 4 ∧ 0 ≤ ν 5

/-- Expand each multiplicity into individual subquotients before choosing an
order. The source twist is already present on the correspondence. -/
def branches (b : CayleyBundle) (m : ℤ) : List Wt :=
  (cayleyA4Branch b).flatMap fun t => List.replicate t.2 (shiftW1W2 m 0 t.1)

theorem branchDominant (b : CayleyBundle) (m : ℤ) (ν : Wt) (h : ν ∈ branches b m) :
    A4Dominant ν := by
  have hd : ∀ t ∈ cayleyA4Branch b, A4Dominant t.1 := by
    unfold A4Dominant
    cases b <;> decide +kernel
  obtain ⟨t, ht, hν⟩ := List.mem_flatMap.mp h
  rw [List.eq_of_mem_replicate hν]
  exact hd t ht

theorem twist_source (a m : ℤ) (ν : Wt) :
    twist a (shiftW1W2 m 0 ν) = shiftW1W2 m a ν := by
  funext i
  by_cases hi : i = 1
  · subst i
    simp [twist, shiftW1W2]
  · simp [twist, shiftW1W2, hi]

/-- If a reflection is needed and only node `i` can be negative, one step
reduces the fuel bound to that for the reflected weight. -/
theorem bottStep {fuel len : ℕ} {μ : Wt} (i : Fin 6)
    (hi : ∀ j ∈ ([0, 2, 3, 4, 5] : List (Fin 6)), μ j < 0 → j = i)
    (h : μ i < 0 → relBottA5 fuel (len + 1) (Combinatorics.refl i μ) ≠ .outOfFuel) :
    relBottA5 (fuel + 1) len μ ≠ .outOfFuel := by
  rw [relBottA5]
  split
  · simp
  · cases he : firstNegA5 μ with
    | none => simp
    | some j =>
      unfold firstNegA5 at he
      have hj := List.find?_some he
      change decide (μ j < 0) = true at hj
      rw [decide_eq_true_eq] at hj
      obtain rfl := hi j (List.mem_of_find?_eq_some he) hj
      exact h hj

/-- On an A₄-dominant weight the only possible successive negative coordinates
follow the chain 1,3,4,5,6 (indices 0,2,3,4,5). Six tests suffice, including
the final test after the fifth reflection. Neither central coordinate is bounded. -/
theorem sixTests (ν : Wt) (hd : A4Dominant ν) (fuel len : ℕ) :
    relBottA5 (fuel + 6) len (ν + rho) ≠ .outOfFuel := by
  refine bottStep 0 ?_ fun h₀ => bottStep 2 ?_ fun h₂ => bottStep 3 ?_ fun h₃ =>
    bottStep 4 ?_ fun h₄ => bottStep 5 ?_ fun h₅ => bottStep 0 ?_ fun h => ?_
  all_goals
    simp [A4Dominant, rho, Combinatorics.refl, cartan] at *
    omega

theorem relBBW_total (a : ℤ) (ν : Wt) (hd : A4Dominant ν) :
    relBBWP1 (twist a ν) ≠ .outOfFuel :=
  sixTests (twist a ν) hd 14 0

/-- Keep the table order just for this computation. Dropping the degrees after
expanding and filtering gives exactly the weights tested by the certificate. -/
theorem tableWeights (p : ℕ) (b : CayleyBundle) (m a : ℤ) :
    ((branches b m).filterMap (fun ν => label p (relBBWP1 (twist a ν)))).map Prod.fst =
      cayleyPushforward p b m a := by
  unfold branches cayleyPushforward cayleyPushforwardP1
  rw [List.filterMap_flatMap, List.map_flatMap]
  split <;> rename_i hp
  · refine List.flatMap_congr fun t _ => ?_
    rw [List.filterMap_replicate, twist_source]
    cases relBBWP1 (shiftW1W2 m a t.1) <;> simp [label, orient, hp]
  · rw [List.map_flatMap]
    refine List.flatMap_congr fun t _ => ?_
    rw [List.filterMap_replicate, twist_source]
    cases relBBWP1 (shiftW1W2 m a t.1) <;> simp [label, orient, hp]

/-- Only the multiset of branch weights is specified by the table. -/
def PullbackFiltration (p : ℕ) (A : Wt → C) (b : CayleyBundle) (m : ℤ) (X : C) : Prop :=
  ∃ L : List Wt, L.Perm (branches b m) ∧
    HasFiniteFiltration X (L.map fun ν => A (orient p ν))

/-- Relative BBW on each single Levi irreducible, in P₁ coordinates on both sides.
The non-exhaustion premise is discharged by `relBBW_total`. -/
def RelativeBBW (p : ℕ) (a : ℤ) (A : Wt → C) (G : C ⥤ D) (S : ∀ w, Dom w → D) : Prop :=
  ∀ ν, A4Dominant ν → relBBWP1 (twist a ν) ≠ .outOfFuel →
    Single p S (G.obj (A (orient p ν))) (relBBWP1 (twist a ν))

variable {a m : ℤ} {b : CayleyBundle} {A : Wt → C}
  {G : C ⥤ D} [G.Additive] [G.CommShift ℤ] [G.IsTriangulated]

/-- The actual filtration stays in its given order throughout the proof.
Compare labels by permutation, first with degrees and then without. -/
theorem cayleyPostnikov {X : C} (hF : PullbackFiltration p A b m X)
    (hB : RelativeBBW p a A G S) :
    ∃ rows : List (Row Dom),
      (rows.map forgetProof).Perm
        ((branches b m).filterMap (fun ν => label p (relBBWP1 (twist a ν)))) ∧
      (rows.map weight).Perm (cayleyPushforward p b m a) ∧
      HasFiniteFiltration (G.obj X) (rows.map (graded S)) := by
  obtain ⟨L, hL, hf⟩ := hF
  obtain ⟨rows, he, hg⟩ := postnikov G (bott := fun ν => relBBWP1 (twist a ν)) hf
    (fun ν hν => by
      have hd := branchDominant b m ν (hL.mem_iff.mp hν)
      exact hB ν hd (relBBW_total a ν hd))
  have hp := hL.filterMap (fun ν => label p (relBBWP1 (twist a ν)))
  rw [← he] at hp
  refine ⟨rows, hp, ?_, hg⟩
  have e : rows.map weight = (rows.map forgetProof).map Prod.fst := by
    rw [List.map_map]
    rfl
  rw [e, ← tableWeights]
  exact hp.map _

/-- First implication for one input bundle, including the case of no survivors. -/
theorem memImage {X : C} (hF : PullbackFiltration p A b m X)
    (hB : RelativeBBW p a A G S)
    (hAll : ∀ w ∈ cayleyPushforward p b m a, Known 𝒯 S w) :
    𝒯 (G.obj X) := by
  obtain ⟨rows, _, hp, hf⟩ := cayleyPostnikov hF hB
  exact memOfRows hf fun w hw => hAll w (hp.mem_iff.mp hw)

/-- Proposition 4.2(2) for a bundle with the given branching. -/
theorem singleMissing {X : C} (hF : PullbackFiltration p A b m X)
    (hB : RelativeBBW p a A G S) (hX : 𝒯 (G.obj X)) {w : Wt} (hw : Dom w)
    (hc : (cayleyPushforward p b m a).count w = 1)
    (hRest : ∀ q ∈ cayleyPushforward p b m a, q ≠ w → Known 𝒯 S q) :
    𝒯 (S w hw) := by
  obtain ⟨rows, _, hp, hf⟩ := cayleyPostnikov hF hB
  exact memOfOne hw hf hX ((hp.count_eq w).trans hc)
    fun q hq => hRest q (hp.mem_iff.mp hq)

/-! ## Generation, activation and the single-row rule -/

variable {B : Type*} [Category B] [HasZeroObject B] [HasShift B ℤ] [Preadditive B]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]

/-- The 12 + 12 + 3 unmutated generators of BKS, in any twist window. -/
def generators (bundle : CayleyBundle → ℤ → B) (k₀ : ℤ) : ObjectProperty B :=
  fun Y =>
    (∃ s : ℕ, s < 12 ∧ (Y = bundle .O (k₀ + s) ∨ Y = bundle .W10 (k₀ + s))) ∨
    (∃ s : ℕ, s < 3 ∧ Y = bundle .U_2w6 (k₀ + s))

/-- The specialization at `cayleyK0 a` is definitionally `cayleyActivationPrereqs p a`. -/
def prerequisites (p : ℕ) (a k₀ : ℤ) : List Wt :=
  let rng := fun n => (List.range n).map fun s => k₀ + (s : ℤ)
  ((rng 12).flatMap fun k => cayleyPushforward p .O k a ++ cayleyPushforward p .W10 k a) ++
    (rng 3).flatMap fun k => cayleyPushforward p .U_2w6 k a

/-- Proposition 4.2(1). The preimage along the exact composite contains all
27 generators and hence the entire source category. -/
theorem activate {q : B ⥤ C} [q.Additive] [q.CommShift ℤ] [q.IsTriangulated]
    {bundle : CayleyBundle → ℤ → B} {k₀ : ℤ}
    (hGen : ∀ E : B, triangulatedSpan (generators bundle k₀) E)
    (hF : ∀ b m, PullbackFiltration p A b m (q.obj (bundle b m)))
    (hB : RelativeBBW p a A G S)
    (hAct : ∀ w ∈ prerequisites p a k₀, Known 𝒯 S w) :
    ∀ E : B, 𝒯 (G.obj (q.obj E)) := by
  have := preimageProp_isClosedUnderIsomorphisms (q ⋙ G) 𝒯
  have := preimageProp_isTriangulated (q ⋙ G) 𝒯
  have hIn : generators bundle k₀ ≤ preimageProp (q ⋙ G) 𝒯 := by
    rintro Y (⟨s, hs, rfl | rfl⟩ | ⟨s, hs, rfl⟩)
    · refine memImage (G := G) (hF .O (k₀ + s)) hB fun w hw => hAct w ?_
      simp only [prerequisites, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨k₀ + (s : ℤ), by simp [hs], Or.inl hw⟩
    · refine memImage (G := G) (hF .W10 (k₀ + s)) hB fun w hw => hAct w ?_
      simp only [prerequisites, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨k₀ + (s : ℤ), by simp [hs], Or.inr hw⟩
    · refine memImage (G := G) (hF .U_2w6 (k₀ + s)) hB fun w hw => hAct w ?_
      simp only [prerequisites, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨k₀ + (s : ℤ), by simp [hs], hw⟩
  exact fun E => (triangulatedSpan_le_iff.mpr hIn) E (hGen E)

/-- Geometric input to the certificate. The source, correspondence, pullback,
Levi objects and pullback filtrations are fixed *before* choosing the target
twist. Only the twisted pushforward and its single-branch BBW depend on `a`.
No target filtration or membership in a subcategory is part of this input. -/
def Inputs.{u, v, w} (p : ℕ) {Target : Type w} [Category.{v} Target]
    [HasZeroObject Target] [HasShift Target ℤ] [Preadditive Target]
    [∀ n : ℤ, (shiftFunctor Target n).Additive] [Pretriangulated Target]
    (Dom : Wt → Prop) (S : ∀ μ, Dom μ → Target) : Prop :=
  ∃ (B : Type u) (_ : Category.{u} B) (_ : HasZeroObject B) (_ : HasShift B ℤ)
    (_ : Preadditive B) (_ : ∀ n : ℤ, (shiftFunctor B n).Additive) (_ : Pretriangulated B)
    (C : Type u) (_ : Category.{u} C) (_ : HasZeroObject C) (_ : HasShift C ℤ)
    (_ : Preadditive C) (_ : ∀ n : ℤ, (shiftFunctor C n).Additive) (_ : Pretriangulated C)
    (q : B ⥤ C) (_ : q.Additive) (_ : q.CommShift ℤ) (_ : q.IsTriangulated)
    (bundle : CayleyBundle → ℤ → B) (A : Wt → C),
    (∀ (k₀ : ℤ) (E : B), triangulatedSpan (generators bundle k₀) E) ∧
    (∀ b m, PullbackFiltration p A b m (q.obj (bundle b m))) ∧
    ∀ a : ℤ, ∃ (G : C ⥤ Target) (_ : G.Additive) (_ : G.CommShift ℤ) (_ : G.IsTriangulated),
      RelativeBBW p a A G S

/-- Apply both parts of Proposition 4.2 to the checked Appendix A data. -/
theorem Inputs.row.{u} (h : Inputs.{u} p Dom S)
    (hAct : ∀ q ∈ cayleyActivationPrereqs p a, Known 𝒯 S q)
    {w : Wt} (hw : Dom w) (hc : (cayleyPushforward p b m a).count w = 1)
    (hRest : ∀ q ∈ cayleyPushforward p b m a, q ≠ w → Known 𝒯 S q) :
    𝒯 (S w hw) := by
  obtain ⟨B, _, _, _, _, _, _, C, _, _, _, _, _, _, q, _, _, _, bundle, A, hGen, hF, hG⟩ := h
  obtain ⟨G, _, _, _, hB⟩ := hG a
  have hImage := activate (hGen (cayleyK0 a)) hF hB hAct
  exact singleMissing (hF b m) hB (hImage (bundle b m)) hw hc hRest

/-- The Cayley case of the DAG induction. Both the allowed side and the transfer
parameters come from the same checked row specification. -/
theorem checkedRow.{u} {i : ℕ} {w : Wt}
    (h : ∀ p : ℕ, (p = 1 ∨ p = 6) → Inputs.{u} p Dom S)
    (hSide : (match cayleyRowSpec i with
      | none => true
      | some (p, _, _, _) => decide (p = 1 ∨ p = 6)) = true)
    (hCheck : cayleyRowOK i w = true) (hw : Dom w)
    (hEarlier : ∀ q ∈ earlier i, Known 𝒯 S q) : 𝒯 (S w hw) := by
  unfold cayleyRowOK at hCheck
  cases hspec : cayleyRowSpec i with
  | none => rw [hspec] at hCheck; cases hCheck
  | some spec =>
    rcases spec with ⟨p, b, m, a⟩
    rw [hspec] at hSide hCheck
    have hp : p = 1 ∨ p = 6 := of_decide_eq_true hSide
    simp only [cayleyActivatedOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] at hCheck
    obtain ⟨⟨hAct, hc⟩, hRest⟩ := hCheck
    exact (h p hp).row (𝒯 := 𝒯) (a := a) (b := b) (m := m)
      (fun q hq => hEarlier q (hAct q hq)) hw hc
      fun q hq hne => hEarlier q ((hRest q hq).resolve_left hne)

end E6Adjoint.CayleyTransfer
