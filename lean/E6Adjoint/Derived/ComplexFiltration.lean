-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 1.00. Postnikov filtrations by the terms of a bounded cochain complex.
module

public import E6Adjoint.Foundations.TriangulatedCalculus
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

@[expose] public section

/-!
# Filtration of a bounded cochain complex by its terms

The lower and upper bounds are on the terms of the complex. Each step
includes the stupid truncation above the lowest remaining degree and
projects onto the term in that degree. Thus the quotient list in
`HasFiniteFiltration` runs in increasing order, including any zero terms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Pretriangulated
open ComplexShape HomologicalComplex DerivedCategory
open E6Adjoint.TriangulatedCalculus

namespace E6Adjoint.Derived.ComplexFiltration

universe w v u

variable {A : Type u} [Category.{v} A] [Abelian A]

section LowestTerm

variable (K : CochainComplex A ℤ) (lo : ℤ) [K.IsStrictlyGE lo]

/-- Projection to the term in the lowest allowed degree. -/
def lowestTermProjection : K ⟶ (single A (.up ℤ) lo).obj (K.X lo) :=
  mkHomToSingle (𝟙 _) fun i (hi : i + 1 = lo) =>
    (K.isZero_of_isStrictlyGE lo i (by omega)).eq_of_src _ _

/-- The stupid truncation above `lo`, the original complex and the lowest term. -/
def lowestTermSequence : ShortComplex (CochainComplex A ℤ) :=
  ShortComplex.mk (K.ιStupidTrunc (embeddingUpIntGE (lo + 1)))
    (lowestTermProjection K lo) (by
      apply to_single_hom_ext
      exact (K.isZero_stupidTrunc_X (embeddingUpIntGE (lo + 1)) lo
        ((notMem_range_embeddingUpIntGE_iff _ _).mpr (by omega))).eq_of_src _ _)

/-- At or above the cutoff the inclusion is invertible in each degree. -/
lemma isIso_ιStupidTrunc_f_of_le (K : CochainComplex A ℤ) {p i : ℤ} (hi : p ≤ i) :
    IsIso ((K.ιStupidTrunc (embeddingUpIntGE p)).f i) :=
  K.isIso_ιStupidTrunc_f _ (i := (i - p).toNat) (by simp only [embeddingUpIntGE_f]; omega)

/-- Degreewise the sequence splits, with the second map invertible at `lo`. -/
theorem lowestTermSequence_shortExact : (lowestTermSequence K lo).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  obtain hi | rfl | hi := lt_trichotomy i lo
  · exact (ShortComplex.Splitting.ofIsZero _
      (K.isZero_stupidTrunc_X (embeddingUpIntGE (lo + 1)) i
        ((notMem_range_embeddingUpIntGE_iff _ _).mpr (by omega)))
      (K.isZero_of_isStrictlyGE lo i hi)
      (isZero_single_obj_X (.up ℤ) lo (K.X lo) i hi.ne)).shortExact
  · refine (ShortComplex.Splitting.ofIsZeroOfIsIso _ ?_ ?_).shortExact
    · exact K.isZero_stupidTrunc_X (embeddingUpIntGE (i + 1)) i
        ((notMem_range_embeddingUpIntGE_iff _ _).mpr (by omega))
    · change IsIso ((lowestTermProjection K i).f i)
      rw [lowestTermProjection, mkHomToSingle_f]
      infer_instance
  · exact (ShortComplex.Splitting.ofIsIsoOfIsZero _
      (isIso_ιStupidTrunc_f_of_le K (p := lo + 1) (i := i) (by omega))
      (isZero_single_obj_X (.up ℤ) lo (K.X lo) i hi.ne')).shortExact

end LowestTerm

variable [HasDerivedCategory.{w} A]

/-- A short exact sequence of complexes gives a filtration step with any
chosen representative of the quotient in the derived category. -/
theorem consOfShortExact {S : ShortComplex (CochainComplex A ℤ)} (hS : S.ShortExact)
    {g : DerivedCategory A} {rest : List (DerivedCategory A)} (e : Q.obj S.X₃ ≅ g)
    (h : HasFiniteFiltration (Q.obj S.X₁) rest) :
    HasFiniteFiltration (Q.obj S.X₂) (g :: rest) := by
  let T := triangleOfSES hS
  let U := Triangle.mk (Q.map S.f) (Q.map S.g ≫ e.hom) (e.inv ≫ triangleOfSESδ hS)
  have i : T ≅ U :=
    Triangle.isoMk T U (Iso.refl _) (Iso.refl _) e
      (by simp [T, U]) (by simp [T, U]) (by simp [T, U])
  exact .cons U ((distinguished_iff_of_iso i).mp (triangleOfSES_distinguished hS))
    rfl rfl rfl h

/-- Filter the derived object of a complex supported in `[lo, hi]`.
For each quotient one may specify any isomorphic object `G j`. Only
degrees inside the interval require identifications. -/
theorem hasFiniteFiltration_of_iso (K : CochainComplex A ℤ) (lo hi : ℤ)
    [K.IsStrictlyGE lo] [K.IsStrictlyLE hi] (G : ℤ → DerivedCategory A)
    (e : ∀ j, lo ≤ j → j ≤ hi → ((singleFunctor A j).obj (K.X j) ≅ G j)) :
    HasFiniteFiltration (Q.obj K)
      ((List.range (hi + 1 - lo).toNat).map fun i : ℕ => G (lo + i)) := by
  generalize hn : (hi + 1 - lo).toNat = n
  induction n generalizing K lo with
  | zero =>
    apply HasFiniteFiltration.nil
    apply Q.map_isZero
    rw [IsZero.iff_id_eq_zero]
    ext j
    by_cases hj : j < lo
    · exact (K.isZero_of_isStrictlyGE lo j hj).eq_of_src _ _
    · exact (K.isZero_of_isStrictlyLE hi j (by omega)).eq_of_src _ _
  | succ n ih =>
    have hs (i : ℕ) : lo + (i.succ : ℤ) = lo + 1 + i := by omega
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
      Nat.cast_zero, add_zero, hs]
    refine consOfShortExact (lowestTermSequence_shortExact K lo) (e lo le_rfl (by omega)) ?_
    refine ih (K.stupidTrunc (embeddingUpIntGE (lo + 1))) (lo + 1) ?_ (by omega)
    intro j hj hj'
    have := isIso_ιStupidTrunc_f_of_le K hj
    exact (singleFunctor A j).mapIso
      (asIso ((K.ιStupidTrunc (embeddingUpIntGE (lo + 1))).f j)) ≪≫ e j (by omega) hj'

/-- The term in degree `j` as an object of the derived category,
written using the degree-zero embedding followed by shift by `-j`. -/
def shiftedTerm (K : CochainComplex A ℤ) (j : ℤ) : DerivedCategory A :=
  ((singleFunctor A 0).obj (K.X j))⟦-j⟧

/-- Identification of the single object in degree `j` with the shifted term. -/
def singleIsoShiftedTerm (K : CochainComplex A ℤ) (j : ℤ) :
    (singleFunctor A j).obj (K.X j) ≅ shiftedTerm K j :=
  (((singleFunctors A).shiftIso (-j) j 0 (by simp)).app (K.X j)).symm

/-- The Postnikov filtration by the shifted terms, lowest quotient first.
The list is empty when the bounds are reversed. -/
theorem hasFiniteFiltration (K : CochainComplex A ℤ) (lo hi : ℤ)
    [K.IsStrictlyGE lo] [K.IsStrictlyLE hi] :
    HasFiniteFiltration (Q.obj K)
      ((List.range (hi + 1 - lo).toNat).map fun i : ℕ => shiftedTerm K (lo + i)) :=
  hasFiniteFiltration_of_iso K lo hi (shiftedTerm K) fun j _ _ => singleIsoShiftedTerm K j

/-- Variant accepting pointwise vanishing outside the closed interval. -/
theorem hasFiniteFiltration_of_isZero (K : CochainComplex A ℤ) (lo hi : ℤ)
    (h : ∀ j, j < lo ∨ hi < j → IsZero (K.X j)) :
    HasFiniteFiltration (Q.obj K)
      ((List.range (hi + 1 - lo).toNat).map fun i : ℕ => shiftedTerm K (lo + i)) := by
  have := (K.isStrictlyGE_iff lo).mpr fun j hj => h j (.inl hj)
  have := (K.isStrictlyLE_iff hi).mpr fun j hj => h j (.inr hj)
  exact hasFiniteFiltration K lo hi

/-- Sanity check for a three-term monad. The outer terms occur with shifts
`1` and `-1`, and the middle term is written without a shift. -/
theorem hasFiniteFiltration_threeTerm (K : CochainComplex A ℤ)
    [K.IsStrictlyGE (-1)] [K.IsStrictlyLE 1] :
    HasFiniteFiltration (Q.obj K)
      [((singleFunctor A 0).obj (K.X (-1)))⟦(1 : ℤ)⟧,
       (singleFunctor A 0).obj (K.X 0),
       ((singleFunctor A 0).obj (K.X 1))⟦(-1 : ℤ)⟧] := by
  refine hasFiniteFiltration_of_iso K (-1) 1
    (fun j => if j = 0 then (singleFunctor A 0).obj (K.X 0) else shiftedTerm K j) ?_
  intro j _ _
  split
  · subst j
    exact Iso.refl _
  · exact singleIsoShiftedTerm K j

end E6Adjoint.Derived.ComplexFiltration
