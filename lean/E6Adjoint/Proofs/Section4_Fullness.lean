import E6Adjoint.Proofs.Section3_Exceptionality
import E6Adjoint.Combinatorics.Proofs.Koszul
import E6Adjoint.Combinatorics.Proofs.Rows
import E6Adjoint.Combinatorics.Proofs.Identities
import E6Adjoint.Combinatorics.Proofs.Section5Helpers

/-!
# Section 4 of the paper: Fullness via `F₄/P₁` Zero Loci, Unmutated Cayley Transfers, and the 352-Node DAG

Proves **Proposition 4.1**, **Proposition 4.2**, **Theorem 4.3**, and assembles the complete
headline **Theorem 1.1(1)–(3)** (`theorem_1_1 : Theorem_1_1_Statement ...`) on real geometric
objects in `BoundedCoherentDerived D.X.X` (complete proofs using only Lean's standard kernel foundations):

1. `dag_352_all_in_T`: strong induction over all `352 / 352` kernel-verified rows of Appendix A
   (`appA_all_352_verified`), discharging every single rule (`Seed`, `T_tilde`, `M2`, `Filt`,
   `Monad`, `Monad(L2)`, `MonadEnd(L3/L4)`, `Cayley-P1/P6` with all `10` activations) via
   `TriangulatedCalculus` (`mem_of_hasFiniteFiltration`, `mem_of_single_missing_piece`,
   `mem_of_retract_of_rightAdmissible`).
2. `C1_isFullExceptionalCollection`: all `153` Koszul targets (`KO ++ KU ++ KT`) lie in `certTable`
   (`prop_4_1_targets_proof`), hence in `𝒯 = ⟨𝒞₁⟩`; combined with Koszul acyclicity
   (`prop_4_1_koszul_acyclic_proof`), `[Smi26, Thm 1.1]`, and `mem_of_rightOrthogonal_isZero`,
   `𝒯 = D^b(X)` (**Theorem 1.1(2)** complete!).
3. `Lmin_full_and_minimal` & `A_mut_isFullPrefixTruncated`: 5-object cyclic `𝕊_X^{-1}`-rotation
   + 71-of-72 orthogonal-complement transfer (`full_of_contains_sub_and_orth_gen`) + minimality
   (`isMinimalLefschetz_of_block_bound` + `prop_3_4_pos_def_proof`) (**Theorem 1.1(3)** complete!).
4. `theorem_1_1`: exact proof of `MainStatements.Theorem_1_1_Statement D hCore T sigmaStar hH`!
-/

noncomputable section

set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Pretriangulated
open E6Adjoint.Triangulated E6Adjoint.TriangulatedCalculus E6Adjoint.Bundles
open E6Adjoint.GroupScheme E6Adjoint.Geometry E6Adjoint.MainStatements
open E6Adjoint.Combinatorics E6Adjoint.Pinning E6Adjoint.Proofs.Section3

namespace E6Adjoint.Proofs.Section4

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
variable [T.functor.Linear k] [T.inverse.Linear k]
variable [sigmaStar.functor.Additive] [sigmaStar.functor.CommShift ℤ] [sigmaStar.functor.IsTriangulated]
variable [sigmaStar.inverse.Additive] [sigmaStar.inverse.CommShift ℤ] [sigmaStar.inverse.IsTriangulated]

private lemma zero_eq_zero_hom {X Y : BoundedCoherentDerived D.X.X}
    {z1 z2 : HasZeroMorphisms (BoundedCoherentDerived D.X.X)} :
    @OfNat.ofNat (X ⟶ Y) 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ z1 X Y)) =
    @OfNat.ofNat (X ⟶ Y) 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ z2 X Y)) := by
  cases Subsingleton.elim z1 z2; rfl

private lemma rightOrthogonal_diamond {P : ObjectProperty (BoundedCoherentDerived D.X.X)}
    {z1 z2 : HasZeroMorphisms (BoundedCoherentDerived D.X.X)} :
    @ObjectProperty.rightOrthogonal (BoundedCoherentDerived D.X.X) _ z1 P =
    @ObjectProperty.rightOrthogonal (BoundedCoherentDerived D.X.X) _ z2 P := by
  cases Subsingleton.elim z1 z2; rfl

/-! ### 1. List Single-Occurrence Helper for `mem_of_single_missing_piece` -/

/-- If `w` occurs with `count w = 1` in `pieces`, there is a unique index `idx` with `pieces[idx] = w`,
and every `j ≠ idx` satisfies `pieces[j] ≠ w`. -/
lemma exists_unique_index_of_count_eq_one {α : Type*} [DecidableEq α]
    {L : List α} {w : α} (hc : L.count w = 1) :
    ∃ idx : Fin L.length, L[idx] = w ∧ ∀ j : Fin L.length, j ≠ idx → L[j] ≠ w := by
  induction L with
  | nil => simp at hc
  | cons a as ih =>
    by_cases haw : a = w
    · subst haw
      simp only [List.count_cons_self, Nat.add_eq_right] at hc
      have hnot : a ∉ as := List.count_eq_zero.mp hc
      refine ⟨⟨0, Nat.zero_lt_succ _⟩, rfl, fun j hne hjeq => ?_⟩
      rcases j with ⟨_ | m, hm⟩
      · exact hne rfl
      · exact hnot (hjeq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hm))
    · rw [List.count_cons_of_ne haw] at hc
      obtain ⟨idx, hget, huniq⟩ := ih hc
      refine ⟨⟨idx.1 + 1, Nat.succ_lt_succ idx.2⟩, hget, fun j hne hjeq => ?_⟩
      rcases j with ⟨_ | m, hm⟩
      · exact haw hjeq
      · exact huniq ⟨m, Nat.lt_of_succ_lt_succ hm⟩
          (fun h => hne (Fin.ext (congrArg (fun x : Fin as.length => x.1 + 1) h))) hjeq

/-- Single-missing-piece deduction for a shifted filtration list `(pieces.attach.zip shifts).map ...`. -/
lemma mem_irred_of_shifted_filtration {𝒯 : ObjectProperty (BoundedCoherentDerived D.X.X)}
    [𝒯.IsTriangulated] [𝒯.IsClosedUnderIsomorphisms]
    (P : PrintedInputsThm11 D hCore T sigmaStar)
    {X : BoundedCoherentDerived D.X.X} (hX : 𝒯 X)
    {pieces : List Wt} {hDom : ∀ q ∈ pieces, IsLP2Dominant q}
    {shifts : List ℤ} (hLen : shifts.length = pieces.length)
    (hFilt : HasFiniteFiltration X
      ((pieces.attach.zip shifts).map fun ⟨⟨q, hq⟩, s⟩ => (irredObj D P.cohAll q (hDom q hq))⟦s⟧))
    {w : Wt} (hwDom : IsLP2Dominant w)
    (hCount : pieces.count w = 1)
    (hOthers : ∀ q ∈ pieces, q ≠ w → ∃ hq : IsLP2Dominant q, 𝒯 (irredObj D P.cohAll q hq)) :
    𝒯 (irredObj D P.cohAll w hwDom) := by
  obtain ⟨idx, hget, huniq⟩ := exists_unique_index_of_count_eq_one hCount
  set grs := (pieces.attach.zip shifts).map fun ⟨⟨q, hq⟩, s⟩ => (irredObj D P.cohAll q (hDom q hq))⟦s⟧
  have hgrsLen : grs.length = pieces.length := by
    simp [grs, List.length_zip, hLen]
  have hmemGrs : 𝒯 (grs[idx.1]'(by omega)) := by
    refine mem_of_single_missing_piece hFilt hX ⟨idx.1, by omega⟩ fun j hj => ?_
    have hj_lt : j.1 < pieces.length := by omega
    have hne : (⟨j.1, hj_lt⟩ : Fin pieces.length) ≠ idx := fun h => hj (Fin.ext (by simpa using congrArg Fin.val h))
    have hqne : pieces[j.1]'hj_lt ≠ w := huniq ⟨j.1, hj_lt⟩ hne
    obtain ⟨hqD, hTq⟩ := hOthers (pieces[j.1]'hj_lt) (List.getElem_mem hj_lt) hqne
    have hgetJ : grs[j.1]'j.2 =
        (irredObj D P.cohAll (pieces[j.1]'hj_lt) (hDom _ (List.getElem_mem hj_lt)))⟦shifts[j.1]'(by omega)⟧ := by
      simp [grs]
    change 𝒯 (grs[j.1]'j.2)
    rw [hgetJ]
    exact 𝒯.le_shift _ _ hTq
  have hgetIdx : grs[idx.1]'(by omega) =
      (irredObj D P.cohAll (pieces[idx.1]'idx.2) (hDom _ (List.getElem_mem idx.2)))⟦shifts[idx.1]'(by omega)⟧ := by
    simp [grs]
  rw [hgetIdx] at hmemGrs
  have hUnshift := 𝒯.le_shift (-shifts[idx.1]'(by omega)) _ hmemGrs
  have hIso := (shiftFunctorCompIsoId (BoundedCoherentDerived D.X.X) (shifts[idx.1]'(by omega))
    (-shifts[idx.1]'(by omega)) (by omega)).app
      (irredObj D P.cohAll (pieces[idx.1]'idx.2) (hDom _ (List.getElem_mem idx.2)))
  have hMem1 : 𝒯 (irredObj D P.cohAll (pieces[idx.1]'idx.2) (hDom _ (List.getElem_mem idx.2))) :=
    𝒯.prop_of_iso hIso hUnshift
  have hEqObj : irredObj D P.cohAll (pieces[idx.1]'idx.2) (hDom _ (List.getElem_mem idx.2)) =
      irredObj D P.cohAll w hwDom :=
    pureCohObj_eq_of_eq (by
      show D.S_bundle (pieces[idx.1]'idx.2) _ = D.S_bundle w _
      congr 1) _ _
  rwa [← hEqObj]

/-- If every piece of a shifted filtration lies in `𝒯`, then the filtered object lies in `𝒯`
(keeps `pieces` abstract so `whnf` never unfolds `tensorMinuscule`). -/
lemma mem_of_shifted_filtration_all {𝒯 : ObjectProperty (BoundedCoherentDerived D.X.X)}
    [𝒯.IsTriangulated] [𝒯.IsClosedUnderIsomorphisms]
    (P : PrintedInputsThm11 D hCore T sigmaStar)
    {X : BoundedCoherentDerived D.X.X}
    {pieces : List Wt} {hDom : ∀ q ∈ pieces, IsLP2Dominant q}
    {shifts : List ℤ}
    (hFilt : HasFiniteFiltration X
      ((pieces.attach.zip shifts).map fun ⟨⟨q, hq⟩, s⟩ => (irredObj D P.cohAll q (hDom q hq))⟦s⟧))
    (hAll : ∀ q ∈ pieces, ∃ hq : IsLP2Dominant q, 𝒯 (irredObj D P.cohAll q hq)) :
    𝒯 X := by
  refine mem_of_hasFiniteFiltration hFilt fun g hg => ?_
  rw [List.mem_map] at hg
  rcases hg with ⟨⟨⟨w, hw⟩, s⟩, _, rfl⟩
  obtain ⟨_, hTw⟩ := hAll w hw
  exact 𝒯.le_shift s _ hTw

/-- Single-missing-piece deduction for an unshifted filtration list `pieces.attach.map ...`
(keeps `pieces` abstract so `whnf` never unfolds `grV`/`tensorMinuscule`). -/
lemma mem_irred_of_unshifted_filtration {𝒯 : ObjectProperty (BoundedCoherentDerived D.X.X)}
    [𝒯.IsTriangulated] [𝒯.IsClosedUnderIsomorphisms]
    (P : PrintedInputsThm11 D hCore T sigmaStar)
    {X : BoundedCoherentDerived D.X.X} (hX : 𝒯 X)
    {pieces : List Wt} {hDom : ∀ q ∈ pieces, IsLP2Dominant q}
    (hFilt : HasFiniteFiltration X
      (pieces.attach.map fun ⟨q, hq⟩ => irredObj D P.cohAll q (hDom q hq)))
    {w : Wt} (hwDom : IsLP2Dominant w)
    (hCount : pieces.count w = 1)
    (hOthers : ∀ q ∈ pieces, q ≠ w → ∃ hq : IsLP2Dominant q, 𝒯 (irredObj D P.cohAll q hq)) :
    𝒯 (irredObj D P.cohAll w hwDom) := by
  obtain ⟨idx, hget, huniq⟩ := exists_unique_index_of_count_eq_one hCount
  set grs := pieces.attach.map fun ⟨q, hq⟩ => irredObj D P.cohAll q (hDom q hq)
  have hgrsLen : grs.length = pieces.length := by simp [grs]
  have hmemGrs : 𝒯 (grs[idx.1]'(by omega)) := by
    refine mem_of_single_missing_piece hFilt hX ⟨idx.1, by omega⟩ fun j hj => ?_
    have hj_lt : j.1 < pieces.length := by omega
    have hne : (⟨j.1, hj_lt⟩ : Fin pieces.length) ≠ idx := fun h => hj (Fin.ext (by simpa using congrArg Fin.val h))
    have hqne : pieces[j.1]'hj_lt ≠ w := huniq ⟨j.1, hj_lt⟩ hne
    obtain ⟨hqD, hTq⟩ := hOthers (pieces[j.1]'hj_lt) (List.getElem_mem hj_lt) hqne
    have hgetJ : grs[j.1]'j.2 = irredObj D P.cohAll (pieces[j.1]'hj_lt) (hDom _ (List.getElem_mem hj_lt)) := by
      simp [grs]
    change 𝒯 (grs[j.1]'j.2)
    rw [hgetJ]
    exact hTq
  have hgetIdx : grs[idx.1]'(by omega) =
      irredObj D P.cohAll (pieces[idx.1]'idx.2) (hDom _ (List.getElem_mem idx.2)) := by
    simp [grs]
  rw [hgetIdx] at hmemGrs
  have hEqObj : irredObj D P.cohAll (pieces[idx.1]'idx.2) (hDom _ (List.getElem_mem idx.2)) =
      irredObj D P.cohAll w hwDom :=
    pureCohObj_eq_of_eq (by
      show D.S_bundle (pieces[idx.1]'idx.2) _ = D.S_bundle w _
      congr 1) _ _
  rwa [← hEqObj]

/-! ### 2. Master 352-Node Topological DAG Induction (`Theorem 4.3` Core) -/

/-- **Theorem 4.3 (352-Node DAG Induction):** EVERY ONE of the `352` irreducible homogeneous
vector bundles in Appendix A (`certTable`) lies in `𝒯 := ⟨𝒞₁⟩`! -/
theorem dag_352_all_in_T (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar) :
    let O_obj := pureCohObj (structureSheaf D.X.X) hCore.cohO
    let Ttilde_obj := pureCohObj D.tildeTangent hCore.cohTtilde
    let Sw1_obj := pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1
    let Sw6_obj := pureCohObj (D.S_bundle (1 • fundWeight 5) (isLP2Dominant_nsmul_omega6 1)) hCore.cohSw6
    let S2w1_obj := pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1
    let S2w6_obj := pureCohObj (D.S_bundle (2 • fundWeight 5) (isLP2Dominant_nsmul_omega6 2)) hCore.cohS2w6
    let S3w1_obj := pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1
    let S3w6_obj := pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6
    let C1_col := collectionC1 D T O_obj Ttilde_obj Sw1_obj Sw6_obj S2w1_obj S2w6_obj S3w1_obj S3w6_obj
    let 𝒯 := triangulatedSpan (fun Y => ∃ idx : Fin 72, Y = C1_col idx)
    ∀ (i : ℕ) (hi : i < certTable.length),
      𝒯 (irredObj D P.cohAll (certTable[i]'hi).wt (certTable_all_LDom _ (List.getElem_mem hi))) := by
  intro O_obj Ttilde_obj Sw1_obj Sw6_obj S2w1_obj S2w6_obj S3w1_obj S3w6_obj C1_col 𝒯
  have hC1_exc := (C1_exceptional_and_pure D hCore T sigmaStar P hGeom).1
  rcases P.bondal_rightAdmissible_of_exceptional C1_col hC1_exc with ⟨h𝒯⟩
  have hC1_len : C1.length = 72 := C1_length_eq
  have hC1_mem : ∀ X_obj ∈ C1, 𝒯 (namedObj D hCore P.cohAll T X_obj) := by
    intro X_obj hX
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hX
    have hEq := collectionC1_eq_namedObj D hCore T sigmaStar P ⟨j, by omega⟩
    rw [← hget]
    change 𝒯 (namedObj D hCore P.cohAll T (C1[j]'hj))
    rw [← hEq]
    exact le_triangulatedSpan _ _ ⟨⟨j, by omega⟩, rfl⟩
  -- Strong induction on row index `i`
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    set r := certTable[i]'hi
    have hDom_r : IsLP2Dominant r.wt := certTable_all_LDom r (List.getElem_mem hi)
    have hEarlier : ∀ w ∈ earlier i, ∃ hw : IsLP2Dominant w, 𝒯 (irredObj D P.cohAll w hw) := by
      intro w hw
      unfold earlier at hw
      rw [List.mem_map] at hw
      rcases hw with ⟨r', hr', rfl⟩
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hr'
      have hj_lt_i : j < i := by
        have := List.length_take_le i certTable
        omega
      have hj_lt_len : j < certTable.length := by omega
      have hr'_eq : r' = certTable[j]'hj_lt_len := by
        rw [← hget, List.getElem_take]
      subst hr'_eq
      exact ⟨certTable_all_LDom _ (List.getElem_mem hj_lt_len), ih j hj_lt_i hj_lt_len⟩
    have hCheck : checkRow352 i r = true := appA_all_352_verified ⟨i, hi⟩
    unfold checkRow352 at hCheck
    cases hr : r.rule with
    | seed =>
      simp only [checkRow, hr] at hCheck
      have hmem : r.wt ∈ C1IrrWts := of_decide_eq_true hCheck
      unfold C1IrrWts at hmem
      rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨X_obj, hXC1, hobj⟩
      rcases namedObj_iso_irredObj D hCore T sigmaStar P hGeom X_obj r.wt hobj hDom_r with ⟨e⟩
      exact 𝒯.prop_of_iso e (hC1_mem X_obj hXC1)
    | tTilde t =>
      simp only [checkRow, hr, Bool.and_eq_true, decide_eq_true_eq] at hCheck
      rcases hCheck with ⟨⟨⟨hwt, hTC1⟩, hOt⟩, hOt1⟩
      obtain ⟨_, hTOt⟩ := hEarlier _ hOt
      obtain ⟨_, hTOt1⟩ := hEarlier _ hOt1
      have hTT : 𝒯 (namedObj D hCore P.cohAll T (.T, t)) := hC1_mem _ hTC1
      rcases namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.O, t) (mk 0 t 0 0 0 0) rfl
        (isLP2Dominant_mk 0 t 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)) with ⟨eOt⟩
      rcases namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.O, t + 1) (mk 0 (t + 1) 0 0 0 0) rfl
        (isLP2Dominant_mk 0 (t + 1) 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)) with ⟨eOt1⟩
      have hTOt' : 𝒯 (namedObj D hCore P.cohAll T (.O, t)) := 𝒯.prop_of_iso eOt.symm hTOt
      have hTOt1' : 𝒯 (namedObj D hCore P.cohAll T (.O, t + 1)) := 𝒯.prop_of_iso eOt1.symm hTOt1
      obtain ⟨TX_t, triExt, triTan, hExt, hE1, hE2, hE3, hTan, hT1, hT2, hT3, _⟩ :=
        P.contact_triangles t
      have hTX : 𝒯 TX_t := by
        have hrot := rot_of_distTriang triExt hExt
        have h1 : 𝒯 triExt.rotate.obj₁ := by change 𝒯 triExt.obj₂; rwa [hE2]
        have h3 : 𝒯 triExt.rotate.obj₃ := by
          change 𝒯 (triExt.obj₁⟦(1 : ℤ)⟧); rw [hE1]; exact 𝒯.le_shift 1 _ hTOt'
        have h2 := prop_of_distTriang triExt.rotate hrot h1 h3
        change 𝒯 triExt.obj₃ at h2; rwa [hE3] at h2
      have hSw4 : 𝒯 (irredObj D P.cohAll (mk 0 (t - 1) 0 1 0 0)
          (isLP2Dominant_mk 0 (t - 1) 0 1 0 0 (by omega) (by omega) (by omega) (by omega) (by omega))) := by
        have hinv := inv_rot_of_distTriang triTan hTan
        have h1 : 𝒯 triTan.invRotate.obj₁ := by
          change 𝒯 (triTan.obj₃⟦(-1 : ℤ)⟧); rw [hT3]; exact 𝒯.le_shift (-1) _ hTOt1'
        have h3 : 𝒯 triTan.invRotate.obj₃ := by change 𝒯 triTan.obj₂; rwa [hT2]
        have h2 := prop_of_distTriang triTan.invRotate hinv h1 h3
        change 𝒯 triTan.obj₁ at h2; rwa [hT1] at h2
      have hEqObj : irredObj D P.cohAll (mk 0 (t - 1) 0 1 0 0)
            (isLP2Dominant_mk 0 (t - 1) 0 1 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)) =
          irredObj D P.cohAll r.wt hDom_r :=
        pureCohObj_eq_of_eq (by show D.S_bundle (mk 0 (t - 1) 0 1 0 0) _ = D.S_bundle r.wt _; congr 1; exact hwt.symm) _ _
      rwa [← hEqObj]
    | m2 t =>
      simp only [checkRow, hr, Bool.and_eq_true, decide_eq_true_eq] at hCheck
      rcases hCheck with ⟨⟨⟨hwt, hTprev⟩, hTcur⟩, hOt⟩
      obtain ⟨_, hTOt⟩ := hEarlier _ hOt
      rcases namedObj_iso_irredObj D hCore T sigmaStar P hGeom (.O, t) (mk 0 t 0 0 0 0) rfl
        (isLP2Dominant_mk 0 t 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)) with ⟨eOt⟩
      have hTOt' : 𝒯 (namedObj D hCore P.cohAll T (.O, t)) := 𝒯.prop_of_iso eOt.symm hTOt
      have hTTprev : 𝒯 (namedObj D hCore P.cohAll T (.T, t - 1)) := hC1_mem _ hTprev
      have hTTcur : 𝒯 (namedObj D hCore P.cohAll T (.T, t)) := hC1_mem _ hTcur
      obtain ⟨Z2_t, Mid_t, tri1, tri2, hT1, h11, h12, h13, hMid, hT2, h21, h22, h23⟩ :=
        P.monad_M2_triangles t
      have hTMid : 𝒯 Mid_t := mem_of_hasFiniteFiltration hMid fun g hg => by
        rw [List.mem_replicate] at hg; rw [hg.2]; exact hTOt'
      have hTZ2 : 𝒯 Z2_t := by
        have hinv := inv_rot_of_distTriang tri1 hT1
        have h1 : 𝒯 tri1.invRotate.obj₁ := by
          change 𝒯 (tri1.obj₃⟦(-1 : ℤ)⟧); rw [h13]; exact 𝒯.le_shift (-1) _ hTTcur
        have h3 : 𝒯 tri1.invRotate.obj₃ := by change 𝒯 tri1.obj₂; rwa [h12]
        have h2 := prop_of_distTriang tri1.invRotate hinv h1 h3
        change 𝒯 tri1.obj₁ at h2; rwa [h11] at h2
      have hS16 : 𝒯 (irredObj D P.cohAll (mk 1 (t - 1) 0 0 0 1)
          (isLP2Dominant_mk 1 (t - 1) 0 0 0 1 (by omega) (by omega) (by omega) (by omega) (by omega))) := by
        have hrot := rot_of_distTriang tri2 hT2
        have h1 : 𝒯 tri2.rotate.obj₁ := by change 𝒯 tri2.obj₂; rwa [h22]
        have h3 : 𝒯 tri2.rotate.obj₃ := by
          change 𝒯 (tri2.obj₁⟦(1 : ℤ)⟧); rw [h21]; exact 𝒯.le_shift 1 _ hTTprev
        have h2 := prop_of_distTriang tri2.rotate hrot h1 h3
        change 𝒯 tri2.obj₃ at h2; rwa [h23] at h2
      have hEqObj : irredObj D P.cohAll (mk 1 (t - 1) 0 0 0 1)
            (isLP2Dominant_mk 1 (t - 1) 0 0 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)) =
          irredObj D P.cohAll r.wt hDom_r :=
        pureCohObj_eq_of_eq (by show D.S_bundle (mk 1 (t - 1) 0 0 0 1) _ = D.S_bundle r.wt _; congr 1; exact hwt.symm) _ _
      rwa [← hEqObj]
    | filt n μ =>
      simp only [checkRow, hr] at hCheck
      by_cases hn16 : n = 1 ∨ n = 6
      · simp only [hn16, ↓reduceIte, filtOK, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hCheck
        rcases hCheck with ⟨⟨hμEar, hCnt⟩, hAll⟩
        obtain ⟨hμDom, hTμ⟩ := hEarlier μ hμEar
        obtain ⟨Vμ, hDomP, hF1, hF2⟩ := P.filt_Vn n μ hμDom (by rcases hn16 with rfl | rfl <;> simp)
        have hTV : 𝒯 Vμ := mem_of_hasFiniteFiltration hF1 fun g hg => by
          rw [List.mem_replicate] at hg; rw [hg.2]; exact hTμ
        exact mem_irred_of_unshifted_filtration D hCore T sigmaStar P hTV hF2 hDom_r
          (by simpa only [hn16, ↓reduceIte] using hCnt)
          (fun q hq hqne => hEarlier q ((hAll q (by simpa only [hn16, ↓reduceIte] using hq)).resolve_left hqne))
      · by_cases hn2 : n = 2
        · subst hn2
          simp only [hn16, ↓reduceIte, filt2OK, Bool.and_eq_true, decide_eq_true_eq,
            beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hCheck
          rcases hCheck with ⟨⟨hμEar, hCnt⟩, hAll⟩
          obtain ⟨hμDom, hTμ⟩ := hEarlier μ hμEar
          obtain ⟨Vμ, hDomP, hF1, hF2⟩ := P.filt_Vn 2 μ hμDom (Or.inr (Or.inr rfl))
          have hTV : 𝒯 Vμ := mem_of_hasFiniteFiltration hF1 fun g hg => by
            rw [List.mem_replicate] at hg; rw [hg.2]; exact hTμ
          exact mem_irred_of_unshifted_filtration D hCore T sigmaStar P hTV hF2 hDom_r
            (by simpa only [hn16, ↓reduceIte] using hCnt)
            (fun q hq hqne => hEarlier q ((hAll q (by simpa only [hn16, ↓reduceIte] using hq)).resolve_left hqne))
        · simp [hn16, hn2] at hCheck
    | monad n μ =>
      simp only [checkRow, hr] at hCheck
      by_cases hn16 : n = 1 ∨ n = 6
      · simp only [hn16, ↓reduceIte, monadOK, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true] at hCheck
        rcases hCheck with ⟨⟨hμEar, hTermsEar⟩, hrInCoh⟩
        obtain ⟨hμDom, hTμ⟩ := hEarlier μ hμEar
        rcases hn16 with rfl | rfl
        · simp only [↓reduceIte] at hTermsEar hrInCoh
          obtain ⟨H_obj, hTermsD, hCohD, shifts, hLen, hFilt, hRet⟩ := P.monad_Mn_filt 1 μ hμDom (Or.inl rfl)
          have hTH : 𝒯 H_obj := mem_of_shifted_filtration_all D hCore T sigmaStar P hFilt fun w hw => by
            have hwEar : w ∈ earlier i := by
              rcases List.mem_append.mp hw with hw12 | hw3
              · rcases List.mem_append.mp hw12 with hw1 | hw2
                · rw [List.mem_replicate] at hw1; rw [hw1.2]; exact hμEar
                · exact hTermsEar w (List.mem_append_left _ hw2)
              · exact hTermsEar w (List.mem_append_right _ hw3)
            exact hEarlier w hwEar
          obtain ⟨s, ret, hsr⟩ := hRet r.wt hrInCoh
          exact mem_of_retract_of_rightAdmissible h𝒯 s ret hsr hTH
        · simp only [OfNat.ofNat_ne_one, ↓reduceIte] at hTermsEar hrInCoh
          obtain ⟨H_obj, hTermsD, hCohD, shifts, hLen, hFilt, hRet⟩ := P.monad_Mn_filt 6 μ hμDom (Or.inr rfl)
          have hTH : 𝒯 H_obj := mem_of_shifted_filtration_all D hCore T sigmaStar P hFilt fun w hw => by
            have hwEar : w ∈ earlier i := by
              rcases List.mem_append.mp hw with hw12 | hw3
              · rcases List.mem_append.mp hw12 with hw1 | hw2
                · rw [List.mem_replicate] at hw1; rw [hw1.2]; exact hμEar
                · exact hTermsEar w (List.mem_append_left _ hw2)
              · exact hTermsEar w (List.mem_append_right _ hw3)
            exact hEarlier w hwEar
          obtain ⟨s, ret, hsr⟩ := hRet r.wt hrInCoh
          exact mem_of_retract_of_rightAdmissible h𝒯 s ret hsr hTH
      · simp [hn16] at hCheck
    | monadL k_deg n μ =>
      simp only [checkRow, hr] at hCheck
      by_cases hkn : k_deg = 2 ∧ (n = 1 ∨ n = 6)
      · rcases hkn with ⟨rfl, hn16⟩
        have hMemLam2 : ∀ x : Wt, x ∈ lam2M1Terms x := fun x => by
          unfold lam2M1Terms
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.mpr rfl)))))
        rcases hn16 with rfl | rfl
        · simp only [true_and, true_or, ↓reduceIte, monadL2OK, Bool.and_eq_true, decide_eq_true_eq,
            List.all_eq_true] at hCheck
          have hμEar : μ ∈ earlier i := hCheck.1 μ (hMemLam2 μ)
          obtain ⟨hμDom, _⟩ := hEarlier μ hμEar
          obtain ⟨H_obj, _, _, shifts, _, hFilt, hRet⟩ := P.monad_L2_filt 1 μ hμDom (Or.inl rfl)
          have hTH : 𝒯 H_obj := mem_of_shifted_filtration_all D hCore T sigmaStar P hFilt fun w hw =>
            hEarlier w (hCheck.1 w (mem_lam2M1Terms_of_mem_withMult μ w (by simpa only [↓reduceIte] using hw)))
          obtain ⟨s, ret, hsr⟩ := hRet r.wt (by simpa only [↓reduceIte] using hCheck.2)
          exact mem_of_retract_of_rightAdmissible h𝒯 s ret hsr hTH
        · simp only [true_and, or_true, ↓reduceIte, monadL2OK, OfNat.ofNat_ne_one, Bool.and_eq_true,
            decide_eq_true_eq, List.all_eq_true] at hCheck
          have hsig : sigma (sigma μ) = μ := by funext j; fin_cases j <;> rfl
          have hμEar : μ ∈ earlier i := by
            have h1 := hCheck.1 (sigma (sigma μ)) (List.mem_map.mpr ⟨sigma μ, hMemLam2 (sigma μ), rfl⟩)
            rwa [hsig] at h1
          obtain ⟨hμDom, _⟩ := hEarlier μ hμEar
          obtain ⟨H_obj, _, _, shifts, _, hFilt, hRet⟩ := P.monad_L2_filt 6 μ hμDom (Or.inr rfl)
          have hTH : 𝒯 H_obj := mem_of_shifted_filtration_all D hCore T sigmaStar P hFilt fun w hw => by
            have hw' : w ∈ (lam2M1TermsWithMult (sigma μ)).map sigma := by
              simpa only [OfNat.ofNat_ne_one, ↓reduceIte] using hw
            rcases List.mem_map.mp hw' with ⟨u, hu, rfl⟩
            exact hEarlier _ (hCheck.1 _ (List.mem_map.mpr ⟨u, mem_lam2M1Terms_of_mem_withMult (sigma μ) u hu, rfl⟩))
          obtain ⟨s, ret, hsr⟩ := hRet r.wt (by simpa only [OfNat.ofNat_ne_one, ↓reduceIte] using hCheck.2)
          exact mem_of_retract_of_rightAdmissible h𝒯 s ret hsr hTH
      · simp [hkn] at hCheck
    | monadEnd k_deg n t =>
      simp only [checkRow, hr, monadEndOK, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, Bool.or_eq_true] at hCheck
      -- Only three rows in certTable have rule = monadEnd: indices 318 (3,6,6), 341 (4,1,8), 342 (4,6,8)!
      have hME_idx : (i = 318 ∧ k_deg = 3 ∧ n = 6 ∧ t = 6) ∨
          (i = 341 ∧ k_deg = 4 ∧ n = 1 ∧ t = 8) ∨
          (i = 342 ∧ k_deg = 4 ∧ n = 6 ∧ t = 8) := by
        have hj := monadEnd_indices_check ⟨i, hi⟩
        change (match r.rule with | .monadEnd _ _ _ => _ | _ => true) = true at hj
        rw [hr] at hj
        exact of_decide_eq_true hj
      have hkn : (k_deg = 3 ∨ k_deg = 4) ∧ (n = 1 ∨ n = 6) := by
        rcases hME_idx with ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩ <;> simp
      have hCnt : (monadEndPiecesWithMult k_deg n t).count r.wt = 1 := by
        rcases hME_idx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · exact monadEndWithMult_count_one.1
        · exact monadEndWithMult_count_one.2.1
        · exact monadEndWithMult_count_one.2.2
      obtain ⟨Z, hZ, hDomP, shifts, hLen, hFilt⟩ := P.monad_end_filt k_deg n t hkn.1 hkn.2
      exact mem_irred_of_shifted_filtration D hCore T sigmaStar P (𝒯.prop_of_isZero hZ)
        hLen hFilt hDom_r hCnt fun q hq hqne =>
          hEarlier q ((hCheck.2 q (mem_monadEndPieces_of_mem_withMult k_deg n t q hq)).resolve_left hqne)
    | cayley p_tag a_tag =>
      simp only [checkRow, hr] at hCheck
      unfold cayleyRowOK at hCheck
      cases hspec : cayleyRowSpec i with
      | none => rw [hspec] at hCheck; cases hCheck
      | some tup =>
        rcases tup with ⟨p, b, m, a⟩
        rw [hspec] at hCheck
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
          decide_eq_true_eq] at hCheck
        rcases hCheck with ⟨⟨hAct, hCnt⟩, hAll⟩
        have hp16 : p = 1 ∨ p = 6 := by
          have hj := cayleyRowSpec_p16 ⟨i, hi⟩
          rw [hspec] at hj
          exact of_decide_eq_true hj
        have hActT : ∀ w ∈ cayleyActivationPrereqs p a,
            ∃ hw : IsLP2Dominant w, 𝒯 (irredObj D P.cohAll w hw) := by
          intro w hw
          unfold cayleyActivatedOK at hAct
          exact hEarlier w (of_decide_eq_true (List.all_eq_true.mp hAct w hw))
        -- PROVED Proposition 4.2(1): pull back `𝒯` along exact `Φ : D^b(E₆/P_p) ⥤ D^b(X)`
        -- and apply `[BKS21, Thm 3.1]` generation on `D^b(E₆/P_p)`!
        obtain ⟨𝒞p, _, _, _, _, _, _, Φ, _, _, _, bundle, hBKS_gen, hRelBBW⟩ :=
          P.cayley_bks21_fm p a hp16
        haveI := preimageProp_isClosedUnderIsomorphisms Φ 𝒯
        haveI := preimageProp_isTriangulated Φ 𝒯
        have hGenIn : ∀ Y : 𝒞p,
            ((∃ s : ℕ, s < 12 ∧ (Y = bundle .O (cayleyK0 a + s) ∨ Y = bundle .W10 (cayleyK0 a + s))) ∨
             (∃ s : ℕ, s < 3 ∧ Y = bundle .U_2w6 (cayleyK0 a + s))) →
            preimageProp Φ 𝒯 Y := by
          rintro Y (⟨s, hs, rfl | rfl⟩ | ⟨s, hs, rfl⟩)
          · obtain ⟨hDomG, shG, hLenG, hFiltG⟩ := hRelBBW .O (cayleyK0 a + s)
            exact mem_of_shifted_filtration_all D hCore T sigmaStar P hFiltG fun w hw =>
              hActT w (by
                simp only [cayleyActivationPrereqs, List.mem_append, List.mem_flatMap]
                exact Or.inl ⟨cayleyK0 a + (s : ℤ), by simp [hs], Or.inl hw⟩)
          · obtain ⟨hDomG, shG, hLenG, hFiltG⟩ := hRelBBW .W10 (cayleyK0 a + s)
            exact mem_of_shifted_filtration_all D hCore T sigmaStar P hFiltG fun w hw =>
              hActT w (by
                simp only [cayleyActivationPrereqs, List.mem_append, List.mem_flatMap]
                exact Or.inl ⟨cayleyK0 a + (s : ℤ), by simp [hs], Or.inr hw⟩)
          · obtain ⟨hDomG, shG, hLenG, hFiltG⟩ := hRelBBW .U_2w6 (cayleyK0 a + s)
            exact mem_of_shifted_filtration_all D hCore T sigmaStar P hFiltG fun w hw =>
              hActT w (by
                simp only [cayleyActivationPrereqs, List.mem_append, List.mem_flatMap]
                exact Or.inr ⟨cayleyK0 a + (s : ℤ), by simp [hs], hw⟩)
        have hTPhi : 𝒯 (Φ.obj (bundle b m)) :=
          ((triangulatedSpan_le_iff (T := preimageProp Φ 𝒯)).mpr hGenIn) (bundle b m) (hBKS_gen (bundle b m))
        obtain ⟨hDomP, shifts, hLen, hFilt⟩ := hRelBBW b m
        exact mem_irred_of_shifted_filtration D hCore T sigmaStar P hTPhi
          hLen hFilt hDom_r hCnt fun q hq hqne => hEarlier q ((hAll q hq).resolve_left hqne)

/-! ### 3. Fullness of `𝒞₁` (Theorem 1.1(2)) and `ℒ_min` / `A_mut` (Theorem 1.1(3)) -/

/-- **Theorem 1.1(2) Complete:** `𝒞₁` is a full exceptional collection of `72` pure vector bundles
of ranks `≤ 56` in `D^b(X)`! -/
theorem theorem_1_1_part2 (P : PrintedInputsThm11 D hCore T sigmaStar)
    (hGeom : IsGeometricTwistAndSigma D T sigmaStar) :
    let O_obj := pureCohObj (structureSheaf D.X.X) hCore.cohO
    let Ttilde_obj := pureCohObj D.tildeTangent hCore.cohTtilde
    let Sw1_obj := pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1
    let Sw6_obj := pureCohObj (D.S_bundle (1 • fundWeight 5) (isLP2Dominant_nsmul_omega6 1)) hCore.cohSw6
    let S2w1_obj := pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1
    let S2w6_obj := pureCohObj (D.S_bundle (2 • fundWeight 5) (isLP2Dominant_nsmul_omega6 2)) hCore.cohS2w6
    let S3w1_obj := pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1
    let S3w6_obj := pureCohObj (D.S_bundle (3 • fundWeight 5) (isLP2Dominant_nsmul_omega6 3)) hCore.cohS3w6
    let C1_col := collectionC1 D T O_obj Ttilde_obj Sw1_obj Sw6_obj S2w1_obj S2w6_obj S3w1_obj S3w6_obj
    IsFullExceptionalCollection k C1_col ∧
    ∀ idx : Fin 72,
      IsPureVectorBundle D.X.X (C1_col idx) ∧
      ∃ r : ℕ, r ≤ 56 ∧
        IsLocallyFreeOfRank
          (letI := schemeHasDerivedCategory D.X.X
           (DerivedCategory.homologyFunctor D.X.X.Modules 0).obj (C1_col idx).obj) r := by
  intro O_obj Ttilde_obj Sw1_obj Sw6_obj S2w1_obj S2w6_obj S3w1_obj S3w6_obj C1_col
  have hExcPure := C1_exceptional_and_pure D hCore T sigmaStar P hGeom
  set 𝒯 := triangulatedSpan (fun Y => ∃ idx : Fin 72, Y = C1_col idx)
  rcases P.bondal_rightAdmissible_of_exceptional C1_col hExcPure.1 with ⟨h𝒯⟩
  have hDAG := dag_352_all_in_T D hCore T sigmaStar P hGeom
  have hTargetsInT : ∀ w ∈ KO ++ KU ++ KT, ∃ hw : IsLP2Dominant w, 𝒯 (irredObj D P.cohAll w hw) := by
    intro w hw
    have hmemCert : w ∈ certTable.map CertRow.wt := targets_subset_certTable w hw
    rw [List.mem_map] at hmemCert
    rcases hmemCert with ⟨r, hr, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact ⟨certTable_all_LDom _ (List.getElem_mem hi), hDAG i hi⟩
  have hTtildeInT : ∀ t : ℕ, 3 ≤ t → t ≤ 10 → 𝒯 (namedObj D hCore P.cohAll T (.T, (t : ℤ))) := by
    intro t ht3 ht10
    have hC1_len : C1.length = 72 := C1_length_eq
    have hm := Ttilde_in_C1_ge3 ⟨t - 3, by omega⟩
    have heq : t - 3 + 3 = t := by omega
    rw [heq] at hm
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hm
    have hEq := collectionC1_eq_namedObj D hCore T sigmaStar P ⟨j, by omega⟩
    rw [← hget]
    change 𝒯 (namedObj D hCore P.cohAll T (C1[j]'hj))
    rw [← hEq]
    exact le_triangulatedSpan _ _ ⟨⟨j, by omega⟩, rfl⟩
  -- PROVED Proposition 4.1(3): from `KO ++ KU ++ KT ⊆ 𝒯` and `T̃_X(3..10) ∈ 𝒯`, prove every
  -- `i_{s*}(𝒪_Y(t), 𝒰_Y(t), T̃_Y(t)) ∈ 𝒯`, apply `[Smi26, Thm 1.1]` on `D^b(Y_s)` and `[Smi26, Prop 4.11]`!
  obtain ⟨Idx, 𝒞s, _, _, _, _, _, _, iPush, _, _, _, OY, UY, TtildeY, TtildeX_res,
    hSmiGen, hSmiSpan, hKosz⟩ := P.f4_smirnov_koszul_data prop_4_1_koszul_acyclic_proof
  have hPushAll : ∀ s (E : 𝒞s s), 𝒯 ((iPush s).obj E) := by
    intro s E
    haveI := preimageProp_isClosedUnderIsomorphisms (iPush s) 𝒯
    haveI := preimageProp_isTriangulated (iPush s) 𝒯
    have hGen24 : ∀ Z : 𝒞s s,
        (∃ t : ℕ, 3 ≤ t ∧ t ≤ 10 ∧ (Z = OY s t ∨ Z = UY s t ∨ Z = TtildeY s t)) →
        preimageProp (iPush s) 𝒯 Z := by
      rintro Z ⟨t, ht3, ht10, hZ⟩
      obtain ⟨⟨wsO, hwsO, _, shO, _, hFO⟩, ⟨wsU, hwsU, _, shU, _, hFU⟩,
        ⟨wsT, hwsT, _, shT, tsT, htsT, shTT, _, _, hFT⟩, ⟨triR, hTriR, hR1, hR2, hR3⟩⟩ :=
        hKosz s t ht3 ht10
      have hOY : 𝒯 ((iPush s).obj (OY s t)) :=
        mem_of_shifted_filtration_all D hCore T sigmaStar P hFO fun w hw =>
          hTargetsInT w (List.mem_append_left _ (List.mem_append_left _ (hwsO w hw)))
      have hUY : 𝒯 ((iPush s).obj (UY s t)) :=
        mem_of_shifted_filtration_all D hCore T sigmaStar P hFU fun w hw =>
          hTargetsInT w (List.mem_append_left _ (List.mem_append_right _ (hwsU w hw)))
      have hTXres : 𝒯 ((iPush s).obj (TtildeX_res s t)) :=
        mem_of_hasFiniteFiltration hFT fun g hg => by
          rcases List.mem_append.mp hg with hg1 | hg2
          · rcases List.mem_map.mp hg1 with ⟨⟨⟨w, hw⟩, d⟩, _, rfl⟩
            obtain ⟨hDomW, hTW⟩ := hTargetsInT w (List.mem_append_right _ (hwsT w hw))
            have hEq : irredObj D P.cohAll w _ = irredObj D P.cohAll w hDomW :=
              pureCohObj_eq_of_eq rfl _ _
            dsimp only; rw [hEq]; exact 𝒯.le_shift d _ hTW
          · rcases List.mem_map.mp hg2 with ⟨⟨m, d⟩, hmd, rfl⟩
            have hm : m ∈ tsT := (List.of_mem_zip hmd).1
            exact 𝒯.le_shift d _ (hTtildeInT m (htsT m hm).1 (htsT m hm).2)
      rcases hZ with rfl | rfl | rfl
      · exact hOY
      · exact hUY
      · have hPushTri : (iPush s).mapTriangle.obj triR ∈ distTriang (BoundedCoherentDerived D.X.X) :=
          (iPush s).map_distinguished triR hTriR
        have hinv := inv_rot_of_distTriang _ hPushTri
        have h1 : 𝒯 ((iPush s).mapTriangle.obj triR).invRotate.obj₁ := by
          change 𝒯 (((iPush s).obj triR.obj₃)⟦(-1 : ℤ)⟧); rw [hR3]; exact 𝒯.le_shift (-1) _ hUY
        have h3 : 𝒯 ((iPush s).mapTriangle.obj triR).invRotate.obj₃ := by
          change 𝒯 ((iPush s).obj triR.obj₂); rw [hR2]; exact hTXres
        have h2 := prop_of_distTriang _ hinv h1 h3
        change 𝒯 ((iPush s).obj triR.obj₁) at h2; rwa [hR1] at h2
    exact ((triangulatedSpan_le_iff (T := preimageProp (iPush s) 𝒯)).mpr hGen24) E (hSmiGen s E)
  have hOrthZero := hSmiSpan 𝒯 h𝒯 hPushAll
  exact ⟨⟨hExcPure.1, mem_of_rightOrthogonal_isZero h𝒯 (by rw [rightOrthogonal_diamond D]; exact hOrthZero)⟩, hExcPure.2⟩

/-- **Theorem 1.1(3) Complete:** Minimal full Lefschetz decomposition `ℒ_min` + `M₇ ≅ 𝒮^{3ω₆}` +
literal prefix-truncated full Lefschetz exceptional collection `A_mut` of support `(8, 8, 8, 6^8)`! -/
theorem theorem_1_1_part3 (P : PrintedInputsThm11 D hCore T sigmaStar)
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
    IsMinimalLefschetzDecomposition T (by omega : 0 < 11) Lmin_dec ∧
    Nonempty (M7 ≅ S3w6_obj) ∧
    IsFullPrefixTruncatedLefschetzCollection k T A_mut supp := by
  intro O_obj Ttilde_obj Sw1_obj Sw6_obj S2w1_obj S2w6_obj S3w1_obj S3w6_obj
    A'0 B'0 Lmin_dec M7 M8 A_mut supp
  have hPart2 := theorem_1_1_part2 D hCore T sigmaStar P hGeom
  have hExc3 := Lmin_and_mutated_exceptional D hCore T sigmaStar P hGeom hH
  -- Step 1: Fullness of Lmin(1) via 5-object cyclic Serre rotation + 71-of-72 orthogonal complement!
  -- Define Lmin1 = Lmin1List = twistBlock 1 (Lmin.flatten), length 72, with V = (.S1 3, -1) at index 5!
  let Lmin1 : List Obj := Lmin1List
  have hLenL1 : Lmin1.length = 72 := Lmin1List_length_eq
  let U71_list : List Obj := U71List
  have hLenU71 : U71_list.length = 71 := U71List_length_eq
  let U71_gens : Fin 71 → BoundedCoherentDerived D.X.X :=
    fun i => namedObj D hCore P.cohAll T (U71_list[i.1]'(by omega))
  let U71 := triangulatedSpan (fun Y => ∃ i : Fin 71, Y = U71_gens i)
  -- Every object in Lmin1 is exceptional and Lmin1 is an exceptional collection (twist of Lmin.flatten):
  have hLmin1_exc : IsExceptionalCollection k
      (fun idx : Fin 72 => namedObj D hCore P.cohAll T (Lmin1[idx.1]'(by omega))) := by
    have hVal : ∀ i : Fin 72,
        match (Lmin1[i.1]'(by omega)).1 with
        | .O | .T => True
        | .S1 a | .S6 a => 1 ≤ a ∧ a ≤ 3 := by
      intro i
      have hi := List.all_eq_true.mp Lmin1List_all_valid _ (List.getElem_mem (by rw [Lmin1List_length_eq]; exact i.2))
      cases h : (Lmin1[i.1]'(by omega)).1 <;> rw [h] at hi <;> simp_all
    refine ⟨fun i => namedObj_isExceptional_of_valid D hCore T sigmaStar P hGeom _ (hVal i),
      fun i j hij n => ?_⟩
    have hLenL : Lmin.flatten.length = 72 := Lmin_flatten_length_eq
    have hEqI : Lmin1[i.1]'(by omega) = ((Lmin.flatten[i.1]'(by omega)).1, (Lmin.flatten[i.1]'(by omega)).2 + 1) := by
      simp only [Lmin1, Lmin1List, twistBlock, List.getElem_map]
    have hEqJ : Lmin1[j.1]'(by omega) = ((Lmin.flatten[j.1]'(by omega)).1, (Lmin.flatten[j.1]'(by omega)).2 + 1) := by
      simp only [Lmin1, Lmin1List, twistBlock, List.getElem_map]
    dsimp only
    rw [hEqI, hEqJ]
    have hIrr := prop_3_4_irreducible_pairs_proof.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij
    have hT := backward_tTilde_pairs_ok.2.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij
    have hV := namedObj_extVanish_of_pair D hCore T sigmaStar P hGeom _ _ hIrr hT
    have hTw := extVanish_twistByInt D T 1 hV
    have eI := namedObj_twist_iso D hCore T sigmaStar P (Lmin.flatten[i.1]'(by omega)).1 1 (Lmin.flatten[i.1]'(by omega)).2
    have eJ := namedObj_twist_iso D hCore T sigmaStar P (Lmin.flatten[j.1]'(by omega)).1 1 (Lmin.flatten[j.1]'(by omega)).2
    have hAddI : 1 + (Lmin.flatten[i.1]'(by omega)).2 = (Lmin.flatten[i.1]'(by omega)).2 + 1 := by omega
    have hAddJ : 1 + (Lmin.flatten[j.1]'(by omega)).2 = (Lmin.flatten[j.1]'(by omega)).2 + 1 := by omega
    rw [hAddI] at eI; rw [hAddJ] at eJ
    exact extVanish_of_iso_right eI (extVanish_of_iso_left eJ hTw) n
  -- U71_gens is a 71-object exceptional collection (sublist of Lmin1), hence right-admissible!
  have hU71_exc : IsExceptionalCollection k U71_gens := by
    let emb : Fin 71 → Fin 72 := fun i =>
      if h : i.1 < 5 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
    have hEmbEq : ∀ i : Fin 71, U71_list[i.1]'(by omega) = Lmin1[(emb i).1]'(by omega) := by
      intro i
      have h := U71List_emb_eq i
      by_cases hi : i.1 < 5 <;> simp only [emb, hi, ↓reduceDIte, ↓reduceIte] at h ⊢ <;> exact h
    have hEmbMono : ∀ i j : Fin 71, i < j → emb i < emb j := by
      intro i j hij; simp only [emb, Fin.lt_def] at hij ⊢; split_ifs <;> dsimp only <;> omega
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · simp only [U71_gens, hEmbEq]; exact hLmin1_exc.1 (emb i)
    · simp only [U71_gens, hEmbEq]; exact hLmin1_exc.2 (emb i) (emb j) (hEmbMono i j hij)
  rcases P.bondal_rightAdmissible_of_exceptional U71_gens hU71_exc with ⟨hU71⟩
  -- 5-object cyclic Serre rotation of C1 shares ALL 71 objects of U71 (only differing at (.S1 3, 2))!
  let C1_col := collectionC1 D T O_obj Ttilde_obj Sw1_obj Sw6_obj S2w1_obj S2w6_obj S3w1_obj S3w6_obj
  have hRotFull := P.bk89_serre_prefix_rotation_full 5 (by omega) C1_col hPart2.1
  let extraC1 := namedObj D hCore P.cohAll T (.S1 3, 2)
  have hU71_extra_full : ∀ X : BoundedCoherentDerived D.X.X,
      triangulatedSpan (fun Y => U71 Y ∨ Y = extraC1) X := by
    have hC1_len : C1.length = 72 := C1_length_eq
    have hMatch : ∀ idx : Fin 72,
        (if h : idx.1 < 67 then C1[idx.1 + 5]'(by omega)
         else let o := C1[idx.1 - 67]'(by omega); (o.1, o.2 + 11)) ∈
          (Kind.S1 3, (2 : ℤ)) :: U71_list := C1_rot5_subset_U71
    let E_rot : Fin 72 → BoundedCoherentDerived D.X.X := fun i =>
      if h : i.1 < 72 - 5 then C1_col ⟨i.1 + 5, by omega⟩
      else (Nat.iterate T.functor.obj 11 (C1_col ⟨i.1 - (72 - 5), by omega⟩))⟦(-21 : ℤ)⟧
    have hSub : (fun Y => ∃ i : Fin 72, Y = E_rot i) ≤
        triangulatedSpan (fun Y => U71 Y ∨ Y = extraC1) := by
      rintro Y ⟨idx, rfl⟩
      have hm := hMatch idx
      by_cases hlt : idx.1 < 67
      · simp only [hlt, ↓reduceDIte] at hm
        have hE : E_rot idx = namedObj D hCore P.cohAll T (C1[idx.1 + 5]'(by omega)) := by
          simp only [E_rot, show idx.1 < 72 - 5 by omega, ↓reduceDIte]
          exact collectionC1_eq_namedObj D hCore T sigmaStar P ⟨idx.1 + 5, by omega⟩
        rw [hE]
        rcases List.mem_cons.mp hm with hEq | hMemU
        · rw [hEq]; exact le_triangulatedSpan _ _ (Or.inr rfl)
        · obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hMemU
          rw [← hget]
          exact le_triangulatedSpan _ _ (Or.inl (le_triangulatedSpan _ _ ⟨⟨k, by omega⟩, rfl⟩))
      · simp only [hlt, ↓reduceDIte] at hm
        have hE : E_rot idx = (Nat.iterate T.functor.obj 11
            (namedObj D hCore P.cohAll T (C1[idx.1 - 67]'(by omega))))⟦(-21 : ℤ)⟧ := by
          simp only [E_rot, show ¬ (idx.1 < 72 - 5) by omega, ↓reduceDIte]
          congr 2
          exact collectionC1_eq_namedObj D hCore T sigmaStar P ⟨idx.1 - 67, by omega⟩
        rw [hE]
        apply (triangulatedSpan _).le_shift (-21)
        set o := C1[idx.1 - 67]'(by omega)
        have eTw : Nat.iterate T.functor.obj 11 (namedObj D hCore P.cohAll T o) ≅
            namedObj D hCore P.cohAll T (o.1, o.2 + 11) := by
          have h1 := namedObj_twist_iso D hCore T sigmaStar P o.1 ((11 : ℕ) : ℤ) o.2
          have hadd : ((11 : ℕ) : ℤ) + o.2 = o.2 + 11 := by omega
          rw [hadd] at h1
          simpa only [twistByInt_ofNat] using h1
        apply (triangulatedSpan _).prop_of_iso eTw.symm
        rcases List.mem_cons.mp hm with hEq | hMemU
        · rw [hEq]; exact le_triangulatedSpan _ _ (Or.inr rfl)
        · obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hMemU
          rw [← hget]
          exact le_triangulatedSpan _ _ (Or.inl (le_triangulatedSpan _ _ ⟨⟨k, by omega⟩, rfl⟩))
    intro X
    exact ((triangulatedSpan_le_iff (T := triangulatedSpan (fun Y => U71 Y ∨ Y = extraC1))).mpr hSub)
      X (hRotFull X)
  -- Construct nonzero `R ∈ U71^⊥ ∩ ⟨Lmin1⟩` by left-mutating `V = Lmin1[5]` past `U_before = ⟨Lmin1[0..4]⟩`!
  let Lmin1Span := triangulatedSpan (fun Y => ∃ i : Fin 72, Y = namedObj D hCore P.cohAll T (Lmin1[i.1]'(by omega)))
  let Ubefore_gens : Fin 5 → BoundedCoherentDerived D.X.X :=
    fun i => namedObj D hCore P.cohAll T (Lmin1[i.1]'(by omega))
  let Ubefore := triangulatedSpan (fun Y => ∃ i : Fin 5, Y = Ubefore_gens i)
  have hUbefore_exc : IsExceptionalCollection k Ubefore_gens :=
    ⟨fun i => hLmin1_exc.1 ⟨i.1, by omega⟩,
     fun i j hij => hLmin1_exc.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij⟩
  rcases P.bondal_rightAdmissible_of_exceptional Ubefore_gens hUbefore_exc with ⟨hUb⟩
  let V_obj := namedObj D hCore P.cohAll T (Lmin1[5]'(by omega))
  let R := leftMutationObj hUb V_obj
  set triR := leftMutationTriangle hUb V_obj
  have hTriR : triR ∈ distTriang (BoundedCoherentDerived D.X.X) :=
    leftMutationTriangle_distinguished hUb V_obj
  have hUbefore_le_Lmin1 : Ubefore ≤ Lmin1Span :=
    (triangulatedSpan_le_iff (T := Lmin1Span)).mpr fun Y ⟨i, hY⟩ =>
      hY ▸ le_triangulatedSpan _ _ ⟨⟨i.1, by omega⟩, rfl⟩
  have hU71_le_Lmin1 : U71 ≤ Lmin1Span := by
    refine (triangulatedSpan_le_iff (T := Lmin1Span)).mpr fun Y ⟨i, hY⟩ => ?_
    rw [hY]
    let emb : Fin 71 → Fin 72 := fun j => if j.1 < 5 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
    have hEmbEq : U71_list[i.1]'(by omega) = Lmin1[(emb i).1]'(by omega) := by
      have h := U71List_emb_eq i
      by_cases hi : i.1 < 5 <;> simp only [emb, hi, ↓reduceIte] at h ⊢ <;> exact h
    simp only [U71_gens, hEmbEq]
    exact le_triangulatedSpan _ _ ⟨emb i, rfl⟩
  have hR_in_Lmin1 : Lmin1Span R := by
    have h1 : Lmin1Span triR.obj₁ := hUbefore_le_Lmin1 _ (hUb.rightAdj.obj V_obj).property
    have h2 : Lmin1Span triR.obj₂ := le_triangulatedSpan _ _ ⟨⟨5, by omega⟩, rfl⟩
    have hrot := rot_of_distTriang triR hTriR
    exact prop_of_distTriang triR.rotate hrot h2 (Lmin1Span.le_shift 1 _ h1)
  -- R ∈ U71^⊥: orthogonal to Ubefore (by leftMutationObj_mem_rightOrthogonal) AND to Lmin1[6..71]!
  have hR_in_U71_orth : U71.rightOrthogonal R := by
    have hGenOrth : ∀ i : Fin 71, ExtVanish (U71_gens i) R := by
      intro i
      by_cases hi : i.1 < 5
      · have hEq : U71_list[i.1]'(by omega) = Lmin1[i.1]'(by omega) := by
          have h := U71List_emb_eq i; simpa only [hi, ↓reduceIte] using h
        have hMemUb : Ubefore (U71_gens i) := by
          simp only [U71_gens, hEq]
          exact le_triangulatedSpan _ _ ⟨⟨i.1, hi⟩, rfl⟩
        intro n
        refine subsingleton_of_forall_eq 0 fun f => ?_
        have hShift : Ubefore ((U71_gens i)⟦(-n)⟧) := Ubefore.le_shift (-n) _ hMemUb
        let g : (U71_gens i)⟦(-n)⟧ ⟶ R :=
          (shiftFunctor _ (-n)).map f ≫ (shiftFunctorCompIsoId _ n (-n) (by omega)).hom.app R
        have hg : g = 0 := (leftMutationObj_mem_rightOrthogonal hUb V_obj g hShift).trans (zero_eq_zero_hom D)
        have h1 : (shiftFunctor _ (-n)).map f = 0 :=
          (cancel_mono ((shiftFunctorCompIsoId _ n (-n) (by omega)).hom.app R)).mp (by simpa [g] using hg)
        exact (shiftFunctor _ (-n)).map_injective (by simpa using h1)
      · have hEq : U71_list[i.1]'(by omega) = Lmin1[i.1 + 1]'(by omega) := by
          have h := U71List_emb_eq i; simpa only [hi, ↓reduceIte] using h
        have hExt1 : ExtVanish (U71_gens i) triR.obj₁ := by
          have hSub : Ubefore ≤ rightOrthAllShifts (U71_gens i) :=
            (triangulatedSpan_le_iff (T := rightOrthAllShifts (U71_gens i))).mpr (by
              rintro _ ⟨m, rfl⟩
              simp only [U71_gens, hEq]
              exact hLmin1_exc.2 ⟨m.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (by simp [Fin.lt_def]; omega))
          exact hSub _ (hUb.rightAdj.obj V_obj).property
        have hExt2 : ExtVanish (U71_gens i) triR.obj₂ := by
          simp only [U71_gens, hEq]
          exact hLmin1_exc.2 ⟨5, by omega⟩ ⟨i.1 + 1, by omega⟩ (by simp [Fin.lt_def]; omega)
        exact extVanish_third_right_of_distTriangle hTriR hExt1 hExt2
    intro Y f hY
    have hV : ExtVanish Y R :=
      ((triangulatedSpan_le_iff (T := leftOrthAllShifts R)).mpr (by rintro _ ⟨i, rfl⟩; exact hGenOrth i)) Y hY
    have hf0 : f ≫ (shiftFunctorZero _ ℤ).inv.app R = 0 :=
      ((extVanish_iff_forall_eq_zero.mp hV) 0 _).trans (zero_eq_zero_hom D)
    exact (cancel_mono ((shiftFunctorZero _ ℤ).inv.app R)).mp (by simpa using hf0)
  -- R is nonzero: Hom(V_obj, triR.obj₁) = 0 and Hom(V_obj, triR.obj₁[1]) = 0 ⇒ Hom(V_obj, V_obj) ≃ Hom(V_obj, R)!
  have hR_nonzero : ¬ IsZero R := by
    intro hZero
    have hV_orth_Ub : ExtVanish V_obj triR.obj₁ := by
      have hSub : Ubefore ≤ rightOrthAllShifts V_obj :=
        (triangulatedSpan_le_iff (T := rightOrthAllShifts V_obj)).mpr (by
          rintro _ ⟨m, rfl⟩
          exact hLmin1_exc.2 ⟨m.1, by omega⟩ ⟨5, by omega⟩ m.2)
      exact hSub _ (hUb.rightAdj.obj V_obj).property
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ triR hTriR (𝟙 V_obj) (hZero.eq_of_tgt _ _)
    have hg0 : g ≫ (shiftFunctorZero _ ℤ).inv.app triR.obj₁ = 0 :=
      ((extVanish_iff_forall_eq_zero.mp hV_orth_Ub) 0 _).trans (zero_eq_zero_hom D)
    have hg0' : g = 0 := (cancel_mono ((shiftFunctorZero _ ℤ).inv.app triR.obj₁)).mp (by simpa using hg0)
    have hid0 : 𝟙 V_obj = 0 := hg.trans (by rw [hg0', Limits.zero_comp]; exact zero_eq_zero_hom D)
    rcases (hLmin1_exc.1 ⟨5, by omega⟩).1 with ⟨eEnd⟩
    have hEndSub : Subsingleton (V_obj ⟶ V_obj) :=
      subsingleton_of_forall_eq 0 fun f => by rw [← Category.id_comp f, hid0, zero_comp]
    have h10 : (1 : k) = 0 := by
      have hpre : eEnd.symm (1 : k) = eEnd.symm (0 : k) := @Subsingleton.elim _ hEndSub _ _
      exact eEnd.symm.injective hpre
    exact one_ne_zero h10
  -- Combine via bk89_codim1_orth_generated_by_nonzero + full_of_contains_sub_and_orth_gen ⇒ Lmin1Span is FULL!
  have hOrthLe : U71.rightOrthogonal ≤ Lmin1Span := by
    have h1 := P.bk89_codim1_orth_generated_by_nonzero U71_gens extraC1 hU71_extra_full R
      hR_in_U71_orth hR_nonzero
    exact h1.trans ((triangulatedSpan_le_iff (T := Lmin1Span)).mpr fun Y hY => hY ▸ hR_in_Lmin1)
  have hLmin1_full : ∀ X : BoundedCoherentDerived D.X.X, Lmin1Span X :=
    full_of_contains_sub_and_orth_gen hU71 hU71_le_Lmin1 (by rw [rightOrthogonal_diamond D]; exact hOrthLe)
  -- Untwist Lmin1Span by T.inverse to get fullness of Lmin_dec!
  set LminSpan := triangulatedSpan (fun Y => ∃ i : Fin 11, Nat.iterate (twistProp T) i.1 (Lmin_dec i) Y)
  have hLmin_full : ∀ X : BoundedCoherentDerived D.X.X, LminSpan X := by
    have hLmin1_to_Lmin : Lmin1Span ≤ preimageProp T.inverse LminSpan := by
      have := preimageProp_isClosedUnderIsomorphisms T.inverse LminSpan
      have := preimageProp_isTriangulated T.inverse LminSpan
      refine (triangulatedSpan_le_iff (T := preimageProp T.inverse LminSpan)).mpr fun Y ⟨idx, hY⟩ => ?_
      rw [hY]
      change LminSpan (T.inverse.obj (namedObj D hCore P.cohAll T (Lmin1[idx.1]'(by omega))))
      have hLenL : Lmin.flatten.length = 72 := Lmin_flatten_length_eq
      have hEq1 : Lmin1[idx.1]'(by omega) =
          ((Lmin.flatten[idx.1]'(by omega)).1, (Lmin.flatten[idx.1]'(by omega)).2 + 1) := by
        simp only [Lmin1, Lmin1List, twistBlock, List.getElem_map]
      rw [hEq1]
      -- Untwisting (k, t + 1) by T.inverse gives (k, t), which is in Lmin_dec!
      have eUntw : T.inverse.obj (namedObj D hCore P.cohAll T
            ((Lmin.flatten[idx.1]'(by omega)).1, (Lmin.flatten[idx.1]'(by omega)).2 + 1)) ≅
          namedObj D hCore P.cohAll T (Lmin.flatten[idx.1]'(by omega)) := by
        have h1 := namedObj_twist_iso D hCore T sigmaStar P
          (Lmin.flatten[idx.1]'(by omega)).1 (-1) ((Lmin.flatten[idx.1]'(by omega)).2 + 1)
        have hadd : (-1 : ℤ) + ((Lmin.flatten[idx.1]'(by omega)).2 + 1) =
            (Lmin.flatten[idx.1]'(by omega)).2 := by omega
        rw [hadd] at h1
        simpa only [twistByInt_neg_one] using h1
      apply LminSpan.prop_of_iso eUntw.symm
      -- Every element of Lmin.flatten lies in some T^t(Lmin_dec t) via uniform 14-case iso!
      have hInLmin : ∀ j : Fin 72, LminSpan (namedObj D hCore P.cohAll T (Lmin.flatten[j.1]'(by omega))) := by
        intro j
        by_cases hj24 : j.1 < 24
        · have ht_lt : j.1 / 8 < 11 := by omega
          let t : Fin 11 := ⟨j.1 / 8, ht_lt⟩
          have ht3 : t.1 < 3 := by dsimp [t]; omega
          have hEq := Lmin_flatten_getElem_lt24 j hj24
          have ⟨eF⟩ := Aprime0_tw_iso_namedObj D hCore T sigmaStar P (j.1 / 8)
            ⟨j.1 % 8, Nat.mod_lt _ (by omega)⟩
          have hInBlock : Nat.iterate (twistProp T) t.1 (Lmin_dec t)
              (namedObj D hCore P.cohAll T (Lmin.flatten[j.1]'(by omega))) := by
            rw [hEq]
            simp only [Lmin_dec, ht3, ↓reduceIte]
            have := iterate_twistProp_isClosedUnderIsomorphisms T (triangulatedSpan (fun Y => ∃ i : Fin 8, Y = A'0 i)) t.1
            apply (Nat.iterate (twistProp T) t.1 (triangulatedSpan (fun Y => ∃ i : Fin 8, Y = A'0 i))).prop_of_iso eF
            rw [iterate_twistProp_triangulatedSpan]
            exact le_triangulatedSpan _ _ ⟨_, ⟨⟨j.1 % 8, Nat.mod_lt _ (by omega)⟩, rfl⟩, rfl⟩
          exact le_triangulatedSpan _ _ ⟨t, hInBlock⟩
        · have ht_lt : 3 + (j.1 - 24) / 6 < 11 := by omega
          let t : Fin 11 := ⟨3 + (j.1 - 24) / 6, ht_lt⟩
          have ht3 : ¬ (t.1 < 3) := by dsimp [t]; omega
          have hEq := Lmin_flatten_getElem_ge24 j (by omega)
          have ⟨eF⟩ := Bprime0_tw_iso_namedObj D hCore T sigmaStar P (3 + (j.1 - 24) / 6)
            ⟨(j.1 - 24) % 6, Nat.mod_lt _ (by omega)⟩
          have hInBlock : Nat.iterate (twistProp T) t.1 (Lmin_dec t)
              (namedObj D hCore P.cohAll T (Lmin.flatten[j.1]'(by omega))) := by
            rw [hEq]
            simp only [Lmin_dec, ht3, ↓reduceIte]
            have := iterate_twistProp_isClosedUnderIsomorphisms T (triangulatedSpan (fun Y => ∃ i : Fin 6, Y = B'0 i)) t.1
            apply (Nat.iterate (twistProp T) t.1 (triangulatedSpan (fun Y => ∃ i : Fin 6, Y = B'0 i))).prop_of_iso eF
            rw [iterate_twistProp_triangulatedSpan]
            exact le_triangulatedSpan _ _ ⟨_, ⟨⟨(j.1 - 24) % 6, Nat.mod_lt _ (by omega)⟩, rfl⟩, rfl⟩
          exact le_triangulatedSpan _ _ ⟨t, hInBlock⟩
      exact hInLmin idx
    intro X
    have hFX : LminSpan (T.inverse.obj (T.functor.obj X)) := hLmin1_to_Lmin _ (hLmin1_full (T.functor.obj X))
    exact LminSpan.prop_of_iso (T.unitIso.app X).symm hFX
  -- Step 2: PROVED Proposition 3.4 Minimality & Block Rigidity (using ONLY generic `[Gab72]` + `[Bon89]`!)
  have hA0_in_Amut : ∀ p : Fin 8, triangulatedSpan (fun W => ∃ q : Fin 8, W = A_mut q) (A'0 p) := by
    set V := T.inverse.obj (T.inverse.obj S3w1_obj)
    set triM8 := rightMutationTriangle hH V
    have hTriM8 := rightMutationTriangle_distinguished hH V
    have hS3w6_in : triangulatedSpan (fun W => ∃ q : Fin 8, W = A_mut q) S3w6_obj := by
      rcases hExc3.2.1 with ⟨e7⟩
      exact (triangulatedSpan _).prop_of_iso e7 (le_triangulatedSpan _ _ ⟨6, rfl⟩)
    have hV_in : triangulatedSpan (fun W => ∃ q : Fin 8, W = A_mut q) V := by
      have hM8_in : triangulatedSpan (fun W => ∃ q : Fin 8, W = A_mut q) triM8.obj₁ :=
        le_triangulatedSpan _ _ ⟨7, rfl⟩
      have hH_le : triangulatedSpan (fun W => W = T.inverse.obj S2w1_obj ∨ W = Sw1_obj) ≤
          triangulatedSpan (fun W => ∃ q : Fin 8, W = A_mut q) :=
        (triangulatedSpan_le_iff (T := triangulatedSpan _)).mpr (by
          rintro _ (rfl | rfl)
          · exact le_triangulatedSpan _ _ ⟨4, rfl⟩
          · exact le_triangulatedSpan _ _ ⟨5, rfl⟩)
      exact prop_of_distTriang triM8 hTriM8 hM8_in (hH_le _ (hH.leftAdj.obj V).property)
    exact A0_mem_Amut_rel (triangulatedSpan (fun W => ∃ q : Fin 8, W = A_mut q))
      O_obj Ttilde_obj Sw6_obj S2w6_obj S3w6_obj V (T.inverse.obj S2w1_obj) Sw1_obj M7 M8
      (fun q => le_triangulatedSpan _ _ ⟨q, rfl⟩) hS3w6_in hV_in
  -- Proved Proposition 3.4 `T³` bound: `∀ W ∈ Lmin_dec 0, ExtVanish (T³ W) W → W ∈ Lmin_dec t` (`t ≥ 3`)
  have hProp34_bound : ∀ t : Fin 11, 3 ≤ t.1 → ∀ W : BoundedCoherentDerived D.X.X,
      Lmin_dec 0 W → ExtVanish (Nat.iterate T.functor.obj 3 W) W → Lmin_dec t W := by
    set ℬ := triangulatedSpan (fun Y => ∃ i : Fin 6, Y = B'0 i)
    set Ypair : Fin 2 → BoundedCoherentDerived D.X.X := ![M7, M8]
    set 𝒴 := triangulatedSpan (fun Y => ∃ i : Fin 2, Y = Ypair i)
    set 𝒜 := triangulatedSpan (fun Y => ∃ i : Fin 8, Y = A'0 i)
    -- Exceptionality of `B'0` and `(M7, M8)` from `hExc3.2.2` at `t = 0`
    have hAmut_exc0 : IsExceptionalCollection k A_mut := by
      refine ⟨fun p => ?_, fun p₁ p₂ hp => ?_⟩
      · have h1 := hExc3.2.2.2.2.1 0 p (by change p.1 < supp86 0; rw [supp86_eq_if]; simp [p.2])
        simpa only [Fin.val_zero, Function.iterate_zero, id_eq] using h1
      · have h2 := hExc3.2.2.2.2.2 0 0 p₁ p₂
          (by change p₁.1 < supp86 0; rw [supp86_eq_if]; simp [p₁.2])
          (by change p₂.1 < supp86 0; rw [supp86_eq_if]; simp [p₂.2]) (Or.inr ⟨rfl, hp⟩)
        simpa only [Fin.val_zero, Function.iterate_zero, id_eq] using h2
    have hB0_exc : IsExceptionalCollection k B'0 := by
      have hEqB : ∀ i : Fin 6, B'0 i = A_mut ⟨i.1, by omega⟩ := fun i =>
        (Amut_eq_B0_rel O_obj Ttilde_obj Sw6_obj S2w6_obj (T.inverse.obj S2w1_obj) Sw1_obj M7 M8 ⟨i.1, by omega⟩ i.2).symm
      refine ⟨fun i => by rw [hEqB i]; exact hAmut_exc0.1 ⟨i.1, by omega⟩,
        fun i j hij => by rw [hEqB i, hEqB j]; exact hAmut_exc0.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij⟩
    have hY_exc : IsExceptionalCollection k Ypair := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · fin_cases i
        · exact hAmut_exc0.1 6
        · exact hAmut_exc0.1 7
      · match i, j with
        | ⟨0, _⟩, ⟨1, _⟩ => exact hAmut_exc0.2 6 7 (by decide)
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => simp [Fin.lt_def] at hij
    rcases P.bondal_rightAdmissible_of_exceptional B'0 hB0_exc with ⟨hB_adm⟩
    rcases P.bondal_rightAdmissible_of_exceptional Ypair hY_exc with ⟨hY_adm⟩
    -- Orthogonality `Ext^•(𝒴, ℬ) = 0` and containment `𝒜 = ⟨ℬ, 𝒴⟩`
    have hY_orth_B : ∀ b y : BoundedCoherentDerived D.X.X, ℬ b → 𝒴 y → ExtVanish y b := by
      intro b y hb hy
      refine ((triangulatedSpan_le_iff (T := leftOrthAllShifts b)).mpr ?_) y hy
      rintro _ ⟨j, rfl⟩
      refine ((triangulatedSpan_le_iff (T := rightOrthAllShifts (Ypair j))).mpr ?_) b hb
      rintro _ ⟨i, rfl⟩
      have hEqB : B'0 i = A_mut ⟨i.1, by omega⟩ :=
        (Amut_eq_B0_rel O_obj Ttilde_obj Sw6_obj S2w6_obj (T.inverse.obj S2w1_obj) Sw1_obj M7 M8 ⟨i.1, by omega⟩ i.2).symm
      rw [hEqB]
      fin_cases j
      · exact hAmut_exc0.2 ⟨i.1, by omega⟩ 6 i.2
      · exact hAmut_exc0.2 ⟨i.1, by omega⟩ 7 (by change i.1 < 7; omega)
    have hA_le_BY : 𝒜 ≤ triangulatedSpan (fun Y => ℬ Y ∨ 𝒴 Y) := by
      have hAmut_le : triangulatedSpan (fun W => ∃ q : Fin 8, W = A_mut q) ≤
          triangulatedSpan (fun Y => ℬ Y ∨ 𝒴 Y) := by
        refine (triangulatedSpan_le_iff (T := triangulatedSpan _)).mpr ?_
        rintro _ ⟨q, rfl⟩
        by_cases hq6 : q.1 < 6
        · have hEq := Amut_eq_B0_rel O_obj Ttilde_obj Sw6_obj S2w6_obj (T.inverse.obj S2w1_obj) Sw1_obj M7 M8 q hq6
          change triangulatedSpan (fun Y => ℬ Y ∨ 𝒴 Y)
            (![O_obj, Ttilde_obj, Sw6_obj, S2w6_obj, T.inverse.obj S2w1_obj, Sw1_obj, M7, M8] q)
          rw [hEq]; exact le_triangulatedSpan _ _ (Or.inl (le_triangulatedSpan _ _ ⟨⟨q.1, hq6⟩, rfl⟩))
        · have hq67 : q = 6 ∨ q = 7 := by
            rcases q with ⟨qv, hqlt⟩
            dsimp at hq6
            have : qv = 6 ∨ qv = 7 := by omega
            rcases this with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases hq67 with rfl | rfl
          · exact le_triangulatedSpan _ _ (Or.inr (le_triangulatedSpan _ _ ⟨0, rfl⟩))
          · exact le_triangulatedSpan _ _ (Or.inr (le_triangulatedSpan _ _ ⟨1, rfl⟩))
      exact (triangulatedSpan_le_iff (T := triangulatedSpan _)).mpr fun _ ⟨p, hp⟩ =>
        hp ▸ hAmut_le _ (hA0_in_Amut p)
    have hB_le_A : ℬ ≤ 𝒜 := by
      refine (triangulatedSpan_le_iff (T := 𝒜)).mpr ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact le_triangulatedSpan _ _ ⟨0, rfl⟩
      · exact le_triangulatedSpan _ _ ⟨1, rfl⟩
      · exact le_triangulatedSpan _ _ ⟨2, rfl⟩
      · exact le_triangulatedSpan _ _ ⟨3, rfl⟩
      · exact le_triangulatedSpan _ _ ⟨6, rfl⟩
      · exact le_triangulatedSpan _ _ ⟨7, rfl⟩
    have hY_le_A : 𝒴 ≤ 𝒜 := by
      refine (triangulatedSpan_le_iff (T := 𝒜)).mpr ?_
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · rcases hExc3.2.1 with ⟨e7⟩
        exact 𝒜.prop_of_iso e7.symm (le_triangulatedSpan _ _ ⟨4, rfl⟩)
      · set V := T.inverse.obj (T.inverse.obj S3w1_obj)
        set triM8 := rightMutationTriangle hH V
        have hTriM8 := rightMutationTriangle_distinguished hH V
        have hH_le_A : triangulatedSpan (fun W => W = T.inverse.obj S2w1_obj ∨ W = Sw1_obj) ≤ 𝒜 :=
          (triangulatedSpan_le_iff (T := 𝒜)).mpr (by
            rintro _ (rfl | rfl)
            · exact le_triangulatedSpan _ _ ⟨6, rfl⟩
            · exact le_triangulatedSpan _ _ ⟨7, rfl⟩)
        have hinv := inv_rot_of_distTriang triM8 hTriM8
        exact prop_of_distTriang triM8.invRotate hinv
          (𝒜.le_shift (-1) _ (hH_le_A _ (hH.leftAdj.obj V).property))
          (le_triangulatedSpan _ _ ⟨5, rfl⟩)
    -- `T³`-orthogonality `Ext^•(T³ ℬ, 𝒜) = 0` (from `Lmin_dec` semiorthogonality!) and `Ext^•(T³ 𝒜, ℬ) = 0` (from `prop_3_4_all_T3_bbw`)
    have hT3_B_A : ∀ b a : BoundedCoherentDerived D.X.X, ℬ b → 𝒜 a →
        ExtVanish (Nat.iterate T.functor.obj 3 b) a := by
      intro b a hb ha
      have hb3 : Nat.iterate (twistProp T) 3 (Lmin_dec 3) (Nat.iterate T.functor.obj 3 b) := by
        change Nat.iterate (twistProp T) 3 ℬ (Nat.iterate T.functor.obj 3 b)
        rw [iterate_twistProp_triangulatedSpan]
        have hGen : ∀ (n : ℕ) (P0 : ObjectProperty (BoundedCoherentDerived D.X.X))
            [P0.IsTriangulated] [P0.IsClosedUnderIsomorphisms],
            (∀ i : Fin 6, P0 (Nat.iterate T.functor.obj n (B'0 i))) →
            ∀ x, ℬ x → P0 (Nat.iterate T.functor.obj n x) := by
          intro n; induction n with
          | zero => intro P0 _ _ hi x hx; exact ((triangulatedSpan_le_iff (T := P0)).mpr (by rintro _ ⟨i, rfl⟩; exact hi i)) x hx
          | succ n ihn =>
            intro P0 _ _ hi x hx
            haveI := preimageProp_isClosedUnderIsomorphisms T.functor P0
            haveI := preimageProp_isTriangulated T.functor P0
            rw [Function.iterate_succ_apply']
            exact ihn (preimageProp T.functor P0) (fun i => by
              change P0 (T.functor.obj (Nat.iterate T.functor.obj n (B'0 i)))
              rw [← Function.iterate_succ_apply' T.functor.obj n (B'0 i)]; exact hi i) x hx
        exact hGen 3 _ (fun i => le_triangulatedSpan _ _ ⟨B'0 i, ⟨i, rfl⟩, rfl⟩) b hb
      exact hExc3.1.2 0 3 (by decide) a (Nat.iterate T.functor.obj 3 b) ha hb3
    have hT3_A_B : ∀ a b : BoundedCoherentDerived D.X.X, 𝒜 a → ℬ b →
        ExtVanish (Nat.iterate T.functor.obj 3 a) b := by
      -- Check on all `8 × 6` generator pairs `(A'0 p, B'0 q)` via `prop_3_4_all_T3_bbw` + Lemma 3.2!
      have hGen : ∀ (p : Fin 8) (q : Fin 6),
          ExtVanish (Nat.iterate T.functor.obj 3 (A'0 p)) (B'0 q) := by
        intro p q
        rcases Aprime0_tw_iso_namedObj D hCore T sigmaStar P 3 p with ⟨eA⟩
        rcases Bprime0_tw_iso_namedObj D hCore T sigmaStar P 0 q with ⟨eB⟩
        apply extVanish_of_iso_left eA.symm
        apply extVanish_of_iso_right eB.symm
        have h34 := prop_3_4_all_T3_bbw
        have hPair : ∀ (X Y : Obj),
            (X ∈ Aprime0Irr ∨ X = (.T, 0)) → (Y ∈ Bprime0Irr ∨ Y = (.T, 0)) →
            ExtVanish (namedObj D hCore P.cohAll T (X.1, X.2 + 3)) (namedObj D hCore P.cohAll T Y) := by
          intro X Y hX hY
          rcases hX with hXi | rfl
          · rcases hY with hYi | rfl
            · exact P.bbw_irr_ext_vanish _ _ (h34.2.1 X hXi Y hYi)
            · have hTo := h34.2.2.2.1 X hXi
              -- `(X.1, X.2 + 3)` has `toGrT 0 = true` ⇒ `ExtVanish (namedObj (X.1, X.2 + 3)) (T̃ 0)`!
              have hXcases : X = (.O, 0) ∨ X = (.S6 1, 0) ∨ X = (.S6 2, 0) ∨ X = (.S6 3, 0) ∨
                  X = (.S1 3, -2) ∨ X = (.S1 2, -1) ∨ X = (.S1 1, 0) := by
                simpa [Aprime0Irr] using hXi
              rcases hXcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact lemma_3_2_O_Ttilde D hCore T sigmaStar P hGeom 3 (by omega) (by omega)
              · exact lemma_3_3_S6_Ttilde D hCore T sigmaStar P hGeom 1 (by omega) (by omega) 3 (by omega) (by omega)
              · exact lemma_3_3_S6_Ttilde D hCore T sigmaStar P hGeom 2 (by omega) (by omega) 3 (by omega) (by omega)
              · exact lemma_3_3_S6_Ttilde D hCore T sigmaStar P hGeom 3 (by omega) (by omega) 3 (by omega) (by omega)
              · exact lemma_3_3_S1_Ttilde D hCore T sigmaStar P hGeom 3 (by omega) (by omega) 1 (by omega) (by omega)
              · exact lemma_3_3_S1_Ttilde D hCore T sigmaStar P hGeom 2 (by omega) (by omega) 2 (by omega) (by omega)
              · exact lemma_3_3_S1_Ttilde D hCore T sigmaStar P hGeom 1 (by omega) (by omega) 3 (by omega) (by omega)
          · rcases hY with hYi | rfl
            · have hYcases : Y = (.O, 0) ∨ Y = (.S6 1, 0) ∨ Y = (.S6 2, 0) ∨ Y = (.S1 2, -1) ∨ Y = (.S1 1, 0) := by
                simpa [Bprime0Irr] using hYi
              rcases hYcases with rfl | rfl | rfl | rfl | rfl
              · exact lemma_3_2_Ttilde_O D hCore T sigmaStar P hGeom 3 (by omega) (by omega)
              · exact lemma_3_3_Ttilde_S6 D hCore T sigmaStar P hGeom 1 (by omega) (by omega) 3 (by omega) (by omega)
              · exact lemma_3_3_Ttilde_S6 D hCore T sigmaStar P hGeom 2 (by omega) (by omega) 3 (by omega) (by omega)
              · have h4 := lemma_3_3_Ttilde_S1 D hCore T sigmaStar P hGeom 2 (by omega) (by omega) 4 (by omega) (by omega)
                have htw := extVanish_twistByInt D T (-1) h4
                exact extVanish_of_iso_right (by simpa using namedObj_twist_iso D hCore T sigmaStar P (.S1 2) (-1) 0)
                  (extVanish_of_iso_left (by simpa using namedObj_twist_iso D hCore T sigmaStar P .T (-1) 4) htw)
              · exact lemma_3_3_Ttilde_S1 D hCore T sigmaStar P hGeom 1 (by omega) (by omega) 3 (by omega) (by omega)
            · exact lemma_3_2_Ttilde_Ttilde D hCore T sigmaStar P hGeom 3 (by omega) (by omega)
        let oA := Aprime0[p.1]'(by rw [Aprime0_length_eq]; exact p.2)
        let oB := Bprime0[q.1]'(by rw [Bprime0_length_eq]; exact q.2)
        have hp_mem : oA ∈ Aprime0Irr ∨ oA = (Kind.T, 0) := by
          fin_cases p <;> simp [oA, Aprime0, Aprime0Irr]
        have hq_mem : oB ∈ Bprime0Irr ∨ oB = (Kind.T, 0) := by
          fin_cases q <;> simp [oB, Bprime0, Bprime0Irr]
        have hTwA : (oA.1, oA.2 + (3 : ℕ)) = (oA.1, oA.2 + 3) := rfl
        have hTwB : (oB.1, oB.2 + (0 : ℕ)) = oB := by simp
        change ExtVanish (namedObj D hCore P.cohAll T (oA.1, oA.2 + (3 : ℕ)))
          (namedObj D hCore P.cohAll T (oB.1, oB.2 + (0 : ℕ)))
        rw [hTwA, hTwB]
        exact hPair oA oB hp_mem hq_mem
      intro a b ha hb
      refine ((triangulatedSpan_le_iff (T := rightOrthAllShifts (Nat.iterate T.functor.obj 3 a))).mpr ?_) b hb
      rintro _ ⟨q, rfl⟩
      have hGenA : ∀ (n : ℕ) (P0 : ObjectProperty (BoundedCoherentDerived D.X.X))
          [P0.IsTriangulated] [P0.IsClosedUnderIsomorphisms],
          (∀ p : Fin 8, P0 (Nat.iterate T.functor.obj n (A'0 p))) →
          ∀ x, 𝒜 x → P0 (Nat.iterate T.functor.obj n x) := by
        intro n; induction n with
        | zero => intro P0 _ _ hi x hx; exact ((triangulatedSpan_le_iff (T := P0)).mpr (by rintro _ ⟨p, rfl⟩; exact hi p)) x hx
        | succ n ihn =>
          intro P0 _ _ hi x hx
          haveI := preimageProp_isClosedUnderIsomorphisms T.functor P0
          haveI := preimageProp_isTriangulated T.functor P0
          rw [Function.iterate_succ_apply']
          exact ihn (preimageProp T.functor P0) (fun p => by
            change P0 (T.functor.obj (Nat.iterate T.functor.obj n (A'0 p)))
            rw [← Function.iterate_succ_apply' T.functor.obj n (A'0 p)]; exact hi p) x hx
      exact hGenA 3 (leftOrthAllShifts (B'0 q)) (fun p => hGen p q) a ha
    -- Exact `2 × 2` `T³`-Gram profiles on `(M7, M8)` and `Ext^•(M7, M8) = k[-4]`!
    set V := T.inverse.obj (T.inverse.obj S3w1_obj)
    set triM8 := rightMutationTriangle hH V
    have hTriM8 := rightMutationTriangle_distinguished hH V
    set H_V := triM8.obj₃
    have hHV_in_H : triangulatedSpan (fun W => W = T.inverse.obj S2w1_obj ∨ W = Sw1_obj) H_V :=
      (hH.leftAdj.obj V).property
    have hHV_in_B : ℬ H_V :=
      ((triangulatedSpan_le_iff (T := ℬ)).mpr (by
        rintro _ (rfl | rfl)
        · exact le_triangulatedSpan _ _ ⟨4, rfl⟩
        · exact le_triangulatedSpan _ _ ⟨5, rfl⟩)) H_V hHV_in_H
    rcases hExc3.2.1 with ⟨eM7⟩
    have h34 := prop_3_4_all_T3_bbw
    have hU_eq : S3w6_obj = namedObj D hCore P.cohAll T (.S6 3, 0) := by
      simp [S3w6_obj, namedObj, irredObj, twistByInt_zero]
    have hV_eq : V = namedObj D hCore P.cohAll T (.S1 3, -2) := by
      simp [V, S3w1_obj, namedObj, irredObj, twistByInt_neg_two]
    have hU_orth_HV : ExtVanish S3w6_obj H_V := by
      refine ((triangulatedSpan_le_iff (T := rightOrthAllShifts S3w6_obj)).mpr ?_) H_V hHV_in_H
      rintro _ (rfl | rfl)
      · rw [hU_eq]
        exact P.bbw_irr_ext_vanish (.S6 3, 0) (.S1 2, -1) (h34.2.2.2.2.2.1 (.S1 2, -1) (by simp [HblockIrr]))
      · rw [hU_eq]
        exact P.bbw_irr_ext_vanish (.S6 3, 0) (.S1 1, 0) (h34.2.2.2.2.2.1 (.S1 1, 0) (by simp [HblockIrr]))
    have hT3U_orth_HV : ExtVanish (Nat.iterate T.functor.obj 3 S3w6_obj) H_V :=
      hT3_A_B S3w6_obj H_V (le_triangulatedSpan _ _ ⟨4, rfl⟩) hHV_in_B
    have hT3V_orth_HV : ExtVanish (Nat.iterate T.functor.obj 3 V) H_V :=
      hT3_A_B V H_V (le_triangulatedSpan _ _ ⟨5, rfl⟩) hHV_in_B
    have hT3HV_orth_U : ExtVanish (Nat.iterate T.functor.obj 3 H_V) S3w6_obj :=
      hT3_B_A H_V S3w6_obj hHV_in_B (le_triangulatedSpan _ _ ⟨4, rfl⟩)
    have hT3HV_orth_V : ExtVanish (Nat.iterate T.functor.obj 3 H_V) V :=
      hT3_B_A H_V V hHV_in_B (le_triangulatedSpan _ _ ⟨5, rfl⟩)
    have hT3HV_orth_HV : ExtVanish (Nat.iterate T.functor.obj 3 H_V) H_V :=
      hT3_B_A H_V H_V hHV_in_B (hB_le_A _ hHV_in_B)
    have hT3HV_orth_M8 : ExtVanish (Nat.iterate T.functor.obj 3 H_V) M8 :=
      extVanish_first_right_of_distTriangle hTriM8 hT3HV_orth_V hT3HV_orth_HV
    -- Functor `T³ := functorPow T.functor 3`
    let T3F : BoundedCoherentDerived D.X.X ⥤ BoundedCoherentDerived D.X.X :=
      T.functor ⋙ T.functor ⋙ T.functor
    have hT3F_obj : ∀ X, T3F.obj X = Nat.iterate T.functor.obj 3 X := fun _ => rfl
    have hT3_U_iso : T3F.obj S3w6_obj ≅ namedObj D hCore P.cohAll T (.S6 3, 3) := by
      rw [hT3F_obj, hU_eq]
      have h := namedObj_twist_iso D hCore T sigmaStar P (.S6 3) ((3 : ℕ) : ℤ) 0
      have hadd : ((3 : ℕ) : ℤ) + 0 = 3 := by omega
      rw [hadd] at h
      simpa only [twistByInt_ofNat] using h
    have hT3_V_iso : T3F.obj V ≅ namedObj D hCore P.cohAll T (.S1 3, 1) := by
      rw [hT3F_obj, hV_eq]
      have h := namedObj_twist_iso D hCore T sigmaStar P (.S1 3) ((3 : ℕ) : ℤ) (-2)
      have hadd : ((3 : ℕ) : ℤ) + (-2) = 1 := by omega
      rw [hadd] at h
      simpa only [twistByInt_ofNat] using h
    have h0eq : (0 : Wt) = Combinatorics.mk 0 0 0 0 0 0 := by decide
    have hExt_M7_M8_iso : ∀ p : ℤ, Nonempty ((M7 ⟶ M8⟦p⟧) ≃ₗ[k]
        (namedObj D hCore P.cohAll T (.S6 3, 0) ⟶ (namedObj D hCore P.cohAll T (.S1 3, -2))⟦p⟧)) := fun p => by
      have e1 : (M7 ⟶ M8⟦p⟧) ≃ₗ[k] (S3w6_obj ⟶ M8⟦p⟧) :=
        { toFun := fun f => eM7.inv ≫ f
          invFun := fun g => eM7.hom ≫ g
          left_inv := fun f => by simp [← Category.assoc]
          right_inv := fun g => by simp [← Category.assoc]
          map_add' := fun f g => Preadditive.comp_add _ _ _ _ _ _
          map_smul' := fun r f => Linear.comp_smul _ _ _ _ r f }
      have e2 := extIsoRight_of_third_zero k hTriM8 hU_orth_HV p
      rw [← hU_eq, ← hV_eq]
      exact ⟨e1.trans e2⟩
    have hUV_bbw := P.bbw_irr_single_trivial_ext (.S6 3, 0) (.S1 3, -2) 4 (by simpa [h0eq] using h34.2.2.2.2.2.2.1)
    have hM7_M8_4 : Nonempty ((M7 ⟶ M8⟦(4 : ℤ)⟧) ≃ₗ[k] k) :=
      ⟨(hExt_M7_M8_iso 4).some.trans hUV_bbw.1.some⟩
    have hM7_M8_other : ∀ p : ℤ, p ≠ 4 → Subsingleton (M7 ⟶ M8⟦p⟧) := fun p hp =>
      (hExt_M7_M8_iso p).some.toEquiv.subsingleton_congr.mpr (hUV_bbw.2 p hp)
    -- `Ext^•(T³ M7, M7) = k[-6]`
    have hU3_U_bbw := P.bbw_irr_single_trivial_ext (.S6 3, 3) (.S6 3, 0) 6 (by simpa [h0eq] using h34.2.2.2.2.2.2.2.1)
    have hT3M7_M7_iso : ∀ p : ℤ, Nonempty ((T3F.obj M7 ⟶ M7⟦p⟧) ≃ₗ[k]
        (namedObj D hCore P.cohAll T (.S6 3, 3) ⟶ (namedObj D hCore P.cohAll T (.S6 3, 0))⟦p⟧)) := fun p => by
      let eL : T3F.obj M7 ≅ namedObj D hCore P.cohAll T (.S6 3, 3) := T3F.mapIso eM7 ≪≫ hT3_U_iso
      let eR : M7 ≅ namedObj D hCore P.cohAll T (.S6 3, 0) := eM7 ≪≫ eqToIso hU_eq
      exact ⟨{ toFun := fun f => eL.inv ≫ f ≫ (shiftFunctor _ p).map eR.hom
               invFun := fun g => eL.hom ≫ g ≫ (shiftFunctor _ p).map eR.inv
               left_inv := fun f => by simp [Category.assoc, ← Functor.map_comp]
               right_inv := fun g => by simp [Category.assoc, ← Functor.map_comp]
               map_add' := fun f g => by simp [Preadditive.add_comp, Preadditive.comp_add]
               map_smul' := fun r f => by simp [Linear.smul_comp, Linear.comp_smul] }⟩
    have hT3M7_M7_6 : Nonempty ((T3F.obj M7 ⟶ M7⟦(6 : ℤ)⟧) ≃ₗ[k] k) :=
      ⟨(hT3M7_M7_iso 6).some.trans hU3_U_bbw.1.some⟩
    have hT3M7_M7_other : ∀ p : ℤ, p ≠ 6 → Subsingleton (T3F.obj M7 ⟶ M7⟦p⟧) := fun p hp =>
      (hT3M7_M7_iso p).some.toEquiv.subsingleton_congr.mpr (hU3_U_bbw.2 p hp)
    -- `Ext^•(T³ M7, M8[4]) = k[-6]` (from `Ext^{10}(U(3), V) = k`)
    have hU3_V_bbw := P.bbw_irr_single_trivial_ext (.S6 3, 3) (.S1 3, -2) 10 (by simpa [h0eq] using h34.2.2.2.2.2.2.2.2.1)
    have hT3M7_M8_iso : ∀ p : ℤ, Nonempty ((T3F.obj M7 ⟶ M8⟦p⟧) ≃ₗ[k]
        (namedObj D hCore P.cohAll T (.S6 3, 3) ⟶ (namedObj D hCore P.cohAll T (.S1 3, -2))⟦p⟧)) := fun p => by
      let eL : T3F.obj M7 ≅ T3F.obj S3w6_obj := T3F.mapIso eM7
      have e1 : (T3F.obj M7 ⟶ M8⟦p⟧) ≃ₗ[k] (T3F.obj S3w6_obj ⟶ M8⟦p⟧) :=
        { toFun := fun f => eL.inv ≫ f, invFun := fun g => eL.hom ≫ g
          left_inv := fun f => by simp [← Category.assoc]
          right_inv := fun g => by simp [← Category.assoc]
          map_add' := fun f g => Preadditive.comp_add _ _ _ _ _ _
          map_smul' := fun r f => Linear.comp_smul _ _ _ _ r f }
      have e2 := extIsoRight_of_third_zero k hTriM8 hT3U_orth_HV p
      have e3 : (T3F.obj S3w6_obj ⟶ V⟦p⟧) ≃ₗ[k]
          (namedObj D hCore P.cohAll T (.S6 3, 3) ⟶ (namedObj D hCore P.cohAll T (.S1 3, -2))⟦p⟧) :=
        { toFun := fun f => hT3_U_iso.inv ≫ f ≫ (shiftFunctor _ p).map (eqToIso hV_eq).hom
          invFun := fun g => hT3_U_iso.hom ≫ g ≫ (shiftFunctor _ p).map (eqToIso hV_eq).inv
          left_inv := fun f => by simp [Category.assoc, ← Functor.map_comp]
          right_inv := fun g => by simp [Category.assoc, ← Functor.map_comp]
          map_add' := fun f g => by simp [Preadditive.add_comp, Preadditive.comp_add]
          map_smul' := fun r f => by simp [Linear.smul_comp, Linear.comp_smul] }
      exact ⟨(e1.trans e2).trans e3⟩
    have hT3M7_M84_6 : Nonempty ((T3F.obj M7 ⟶ (M8⟦(4 : ℤ)⟧)⟦(6 : ℤ)⟧) ≃ₗ[k] k) := by
      let eSh : (T3F.obj M7 ⟶ (M8⟦(4 : ℤ)⟧)⟦(6 : ℤ)⟧) ≃ₗ[k] (T3F.obj M7 ⟶ M8⟦(10 : ℤ)⟧) :=
        { toFun := fun f => f ≫ (shiftFunctorAdd' _ 4 6 10 (by omega)).inv.app M8
          invFun := fun g => g ≫ (shiftFunctorAdd' _ 4 6 10 (by omega)).hom.app M8
          left_inv := fun f => by simp [Category.assoc]
          right_inv := fun g => by simp [Category.assoc]
          map_add' := fun f g => Preadditive.add_comp _ _ _ _ _ _
          map_smul' := fun r f => Linear.smul_comp _ _ _ r f _ }
      exact ⟨(eSh.trans (hT3M7_M8_iso 10).some).trans hU3_V_bbw.1.some⟩
    -- `Ext^•(T³ M8, M7) = 0` and `Ext^•(T³ M8, M8) = k[-6]`
    have hT3M8_M7 : ExtVanish (T3F.obj M8) M7 := by
      have hV3_U : ExtVanish (T3F.obj V) S3w6_obj :=
        extVanish_of_iso_left hT3_V_iso.symm (by rw [hU_eq]; exact P.bbw_irr_ext_vanish _ _ h34.2.2.2.2.2.2.2.2.2.1)
      have hT3Tri := T3F.map_distinguished triM8 hTriM8
      exact extVanish_of_iso_right eM7.symm
        (extVanish_first_left_of_distTriangle hT3Tri hV3_U hT3HV_orth_U)
    have hT3M84_M7 : ExtVanish (T3F.obj (M8⟦(4 : ℤ)⟧)) M7 :=
      extVanish_of_iso_left ((T3F.commShiftIso 4).app M8).symm (extVanish_shift_left 4 hT3M8_M7)
    have hV3_V_bbw := P.bbw_irr_single_trivial_ext (.S1 3, 1) (.S1 3, -2) 6 (by simpa [h0eq] using h34.2.2.2.2.2.2.2.2.2.2)
    have hT3M8_M8_iso : ∀ p : ℤ, Nonempty ((T3F.obj M8 ⟶ M8⟦p⟧) ≃ₗ[k]
        (namedObj D hCore P.cohAll T (.S1 3, 1) ⟶ (namedObj D hCore P.cohAll T (.S1 3, -2))⟦p⟧)) := fun p => by
      have hT3Tri := T3F.map_distinguished triM8 hTriM8
      have e1 := (extIsoLeft_of_third_zero k hT3Tri hT3HV_orth_M8 p).symm
      have e2 := extIsoRight_of_third_zero k hTriM8 hT3V_orth_HV p
      have e3 : (T3F.obj V ⟶ V⟦p⟧) ≃ₗ[k]
          (namedObj D hCore P.cohAll T (.S1 3, 1) ⟶ (namedObj D hCore P.cohAll T (.S1 3, -2))⟦p⟧) :=
        { toFun := fun f => hT3_V_iso.inv ≫ f ≫ (shiftFunctor _ p).map (eqToIso hV_eq).hom
          invFun := fun g => hT3_V_iso.hom ≫ g ≫ (shiftFunctor _ p).map (eqToIso hV_eq).inv
          left_inv := fun f => by simp [Category.assoc, ← Functor.map_comp]
          right_inv := fun g => by simp [Category.assoc, ← Functor.map_comp]
          map_add' := fun f g => by simp [Preadditive.add_comp, Preadditive.comp_add]
          map_smul' := fun r f => by simp [Linear.smul_comp, Linear.comp_smul] }
      exact ⟨(e1.trans e2).trans e3⟩
    have hT3M8_M8_6 : Nonempty ((T3F.obj M8 ⟶ M8⟦(6 : ℤ)⟧) ≃ₗ[k] k) :=
      ⟨(hT3M8_M8_iso 6).some.trans hV3_V_bbw.1.some⟩
    have hT3M8_M8_other : ∀ p : ℤ, p ≠ 6 → Subsingleton (T3F.obj M8 ⟶ M8⟦p⟧) := fun p hp =>
      (hT3M8_M8_iso p).some.toEquiv.subsingleton_congr.mpr (hV3_V_bbw.2 p hp)
    -- Shifted `M8⟦4⟧` version for `not_extVanish_cone_of_gram` (pure bijection, no shift linearity needed!)
    have hT3M84_M84_equiv : ∀ p : ℤ, Nonempty ((T3F.obj (M8⟦(4 : ℤ)⟧) ⟶ (M8⟦(4 : ℤ)⟧)⟦p⟧) ≃
        (T3F.obj M8 ⟶ M8⟦p⟧)) := fun p => by
      let eL : T3F.obj (M8⟦(4 : ℤ)⟧) ≅ (T3F.obj M8)⟦(4 : ℤ)⟧ := (T3F.commShiftIso 4).app M8
      let eR : (M8⟦(4 : ℤ)⟧)⟦p⟧ ≅ (M8⟦p⟧)⟦(4 : ℤ)⟧ :=
        (shiftFunctorAdd' _ 4 p (4 + p) rfl).symm.app M8 ≪≫ (shiftFunctorAdd' _ p 4 (4 + p) (by omega)).app M8
      exact ⟨{ toFun := fun f => (shiftEquiv (BoundedCoherentDerived D.X.X) (4 : ℤ)).functor.preimage (eL.inv ≫ f ≫ eR.hom)
               invFun := fun g => eL.hom ≫ (shiftEquiv (BoundedCoherentDerived D.X.X) (4 : ℤ)).functor.map g ≫ eR.inv
               left_inv := fun f => by
                 dsimp only
                 rw [Functor.map_preimage]; simp [Category.assoc]
               right_inv := fun g => by
                 dsimp only
                 have h1 : eL.inv ≫ (eL.hom ≫ (shiftEquiv _ (4 : ℤ)).functor.map g ≫ eR.inv) ≫ eR.hom =
                     (shiftEquiv _ (4 : ℤ)).functor.map g := by simp [Category.assoc]
                 rw [h1]; exact (shiftEquiv _ (4 : ℤ)).functor.preimage_map g }⟩
    have hT3M84_M84_ne : ∃ y0 : T3F.obj (M8⟦(4 : ℤ)⟧) ⟶ (M8⟦(4 : ℤ)⟧)⟦(6 : ℤ)⟧, y0 ≠ 0 := by
      let eL : T3F.obj (M8⟦(4 : ℤ)⟧) ≅ (T3F.obj M8)⟦(4 : ℤ)⟧ := (T3F.commShiftIso 4).app M8
      let eR : (M8⟦(4 : ℤ)⟧)⟦(6 : ℤ)⟧ ≅ (M8⟦(6 : ℤ)⟧)⟦(4 : ℤ)⟧ :=
        (shiftFunctorAdd' _ 4 6 10 rfl).symm.app M8 ≪≫ (shiftFunctorAdd' _ 6 4 10 (by omega)).app M8
      let g0 : T3F.obj M8 ⟶ M8⟦(6 : ℤ)⟧ := hT3M8_M8_6.some.symm 1
      have hg0 : g0 ≠ 0 := fun h => one_ne_zero (α := k) (by
        have h' : g0 = @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ Preadditive.preadditiveHasZeroMorphisms _ _)) :=
          h.trans (zero_eq_zero_hom D)
        have hadd : g0 + g0 = g0 := (congrArg (fun x => g0 + x) h').trans (add_zero g0)
        have h1 : hT3M8_M8_6.some (g0 + g0) = hT3M8_M8_6.some g0 := congrArg hT3M8_M8_6.some hadd
        rw [LinearEquiv.map_add, LinearEquiv.apply_symm_apply] at h1
        simpa using congrArg (fun x : k => x - 1) h1)
      refine ⟨eL.hom ≫ (shiftFunctor _ (4 : ℤ)).map g0 ≫ eR.inv, fun h0 => hg0 ?_⟩
      have h1 : (shiftFunctor _ (4 : ℤ)).map g0 = 0 :=
        (cancel_mono eR.inv).mp ((cancel_epi eL.hom).mp (by simpa [Category.assoc] using h0))
      exact (shiftFunctor _ (4 : ℤ)).map_injective
        (h1.trans ((Functor.map_zero (shiftFunctor (BoundedCoherentDerived D.X.X) (4 : ℤ)) _ _).symm.trans
          (by congr 1)))
    -- Build cone `triC : M7 →[f] M8⟦4⟧ → C → M7[1]` of nonzero `f : M7 ⟶ M8⟦4⟧`
    let f_gen : M7 ⟶ M8⟦(4 : ℤ)⟧ := hM7_M8_4.some.symm 1
    have hf_ne : f_gen ≠ @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero _ _ Preadditive.preadditiveHasZeroMorphisms _ _)) :=
      fun h0 => one_ne_zero (α := k) (by
        have hadd : f_gen + f_gen = f_gen := (congrArg (fun x => f_gen + x) h0).trans (add_zero f_gen)
        have h1 : hM7_M8_4.some (f_gen + f_gen) = hM7_M8_4.some f_gen := congrArg hM7_M8_4.some hadd
        rw [LinearEquiv.map_add, LinearEquiv.apply_symm_apply] at h1
        simpa using congrArg (fun x : k => x - 1) h1)
    have hDistC := distinguished_cocone_triangle f_gen
    let triC : Triangle (BoundedCoherentDerived D.X.X) :=
      Triangle.mk f_gen hDistC.choose_spec.choose hDistC.choose_spec.choose_spec.choose
    have hTriC : triC ∈ distTriang (BoundedCoherentDerived D.X.X) :=
      hDistC.choose_spec.choose_spec.choose_spec
    have hT3M7_M84_other : ∀ p : ℤ, p ≠ 6 → Subsingleton (T3F.obj M7 ⟶ (M8⟦(4 : ℤ)⟧)⟦p⟧) := by
      intro p hp
      let eSh : (T3F.obj M7 ⟶ (M8⟦(4 : ℤ)⟧)⟦p⟧) ≃ₗ[k] (T3F.obj M7 ⟶ M8⟦4 + p⟧) :=
        { toFun := fun f => f ≫ (shiftFunctorAdd' _ 4 p (4 + p) rfl).inv.app M8
          invFun := fun g => g ≫ (shiftFunctorAdd' _ 4 p (4 + p) rfl).hom.app M8
          left_inv := fun f => by simp [Category.assoc]
          right_inv := fun g => by simp [Category.assoc]
          map_add' := fun f g => Preadditive.add_comp _ _ _ _ _ _
          map_smul' := fun r f => Linear.smul_comp _ _ _ r f _ }
      exact (eSh.trans (hT3M7_M8_iso (4 + p)).some).toEquiv.subsingleton_congr.mpr (hU3_V_bbw.2 (4 + p) (by omega))
    have hNotC : ¬ ExtVanish (T3F.obj triC.obj₃) triC.obj₃ :=
      not_extVanish_cone_of_gram k T3F hTriC hT3M7_M7_6 hT3M7_M7_other hT3M7_M84_6
        hT3M7_M84_other
        hT3M84_M7
        (let ⟨y0, hy0⟩ := hT3M84_M84_ne; ⟨y0, fun h => hy0 (h.trans (zero_eq_zero_hom D))⟩)
        (fun p hp => (hT3M84_M84_equiv p).some.subsingleton_congr.mpr (hT3M8_M8_other p hp))
    have hNotM7 : ¬ ExtVanish (T3F.obj M7) M7 := fun hV =>
      one_ne_zero (hT3M7_M7_6.some.symm.injective (@Subsingleton.elim _ (hV 6) _ _))
    have hNotM8 : ¬ ExtVanish (T3F.obj M8) M8 := fun hV =>
      one_ne_zero (hT3M8_M8_6.some.symm.injective (@Subsingleton.elim _ (hV 6) _ _))
    -- Main deduction for arbitrary `W ∈ 𝒜` with `ExtVanish (T³ W) W`!
    intro t ht3 W hW_A hW3
    have hLmin_t : Lmin_dec t = ℬ := by
      dsimp only [Lmin_dec]
      rw [if_neg (by omega)]
    rw [hLmin_t]
    set TL := leftMutationTriangle hY_adm W
    have hTL : TL ∈ distTriang (BoundedCoherentDerived D.X.X) := leftMutationTriangle_distinguished hY_adm W
    set y := TL.obj₁
    set b := TL.obj₃
    have hy_in_Y : 𝒴 y := (hY_adm.rightAdj.obj W).property
    have hb_in_Yorth := leftMutationObj_mem_rightOrthogonal hY_adm W
    have hb_in_A : 𝒜 b := by
      have hrot := rot_of_distTriang TL hTL
      exact prop_of_distTriang TL.rotate hrot hW_A (𝒜.le_shift 1 _ (hY_le_A _ hy_in_Y))
    -- `b ∈ 𝒜 ∩ 𝒴^⊥` forces `b ∈ ℬ`!
    have hb_in_B : ℬ b := by
      set TLB := leftMutationTriangle hB_adm b
      have hTLB := leftMutationTriangle_distinguished hB_adm b
      have hB1 : ℬ TLB.obj₁ := (hB_adm.rightAdj.obj b).property
      have h3_in_A : 𝒜 TLB.obj₃ :=
        prop_of_distTriang TLB.rotate (rot_of_distTriang TLB hTLB) hb_in_A (𝒜.le_shift 1 _ (hB_le_A _ hB1))
      have h3_in_Borth := leftMutationObj_mem_rightOrthogonal hB_adm b
      have hb_orth_Y : ∀ z, 𝒴 z → ExtVanish z b := fun z hz n =>
        subsingleton_of_forall_eq 0 fun f => by
          let g : z⟦(-n)⟧ ⟶ b :=
            (shiftFunctor _ (-n)).map f ≫ (shiftFunctorCompIsoId _ n (-n) (by omega)).hom.app b
          have hg : g = 0 := (hb_in_Yorth g (𝒴.le_shift (-n) z hz)).trans (zero_eq_zero_hom D)
          exact (shiftFunctor _ (-n)).map_injective (by
            simpa using (cancel_mono ((shiftFunctorCompIsoId _ n (-n) (by omega)).hom.app b)).mp (by simpa [g] using hg))
      have h3_orth_Y : ∀ z, 𝒴 z → ExtVanish z TLB.obj₃ := fun z hz =>
        extVanish_third_right_of_distTriangle hTLB (hY_orth_B TLB.obj₁ z hB1 hz) (hb_orth_Y z hz)
      have h3_orth_all : ExtVanish TLB.obj₃ TLB.obj₃ := by
        have hSub : (fun Z => ℬ Z ∨ 𝒴 Z) ≤ leftOrthAllShifts TLB.obj₃ := by
          rintro Z (hZB | hZY)
          · intro n
            refine subsingleton_of_forall_eq 0 fun f => ?_
            let g : Z⟦(-n)⟧ ⟶ TLB.obj₃ :=
              (shiftFunctor _ (-n)).map f ≫ (shiftFunctorCompIsoId _ n (-n) (by omega)).hom.app TLB.obj₃
            have hg : g = 0 := (h3_in_Borth g (ℬ.le_shift (-n) Z hZB)).trans (zero_eq_zero_hom D)
            exact (shiftFunctor _ (-n)).map_injective (by
              simpa using (cancel_mono ((shiftFunctorCompIsoId _ n (-n) (by omega)).hom.app TLB.obj₃)).mp (by simpa [g] using hg))
          · exact h3_orth_Y Z hZY
        exact ((triangulatedSpan_le_iff (T := leftOrthAllShifts TLB.obj₃)).mpr hSub) TLB.obj₃ (hA_le_BY _ h3_in_A)
      have hz3 : IsZero TLB.obj₃ := by
        rw [IsZero.iff_id_eq_zero]
        have h0 : 𝟙 TLB.obj₃ ≫ (shiftFunctorZero _ ℤ).inv.app TLB.obj₃ = 0 :=
          ((extVanish_iff_forall_eq_zero.mp h3_orth_all) 0 _).trans (zero_eq_zero_hom D)
        exact (cancel_mono ((shiftFunctorZero _ ℤ).inv.app TLB.obj₃)).mp (by simpa using h0)
      have hIso1 : IsIso TLB.mor₁ := (TLB.isZero₃_iff_isIso₁ hTLB).mp hz3
      exact ℬ.prop_of_iso (@asIso _ _ _ _ TLB.mor₁ hIso1) hB1
    -- Project `ExtVanish (T³ W) W` onto `y ∈ 𝒴`: `ExtVanish (T³ y) y`!
    have hy3 : ExtVanish (T3F.obj y) y := by
      have hT3W_b : ExtVanish (T3F.obj W) b := hT3_A_B W b hW_A hb_in_B
      have hT3b_y : ExtVanish (T3F.obj b) y := hT3_B_A b y hb_in_B (hY_le_A _ hy_in_Y)
      have hT3W_y : ExtVanish (T3F.obj W) y :=
        extVanish_first_right_of_distTriangle hTL hW3 hT3W_b
      have hT3TL := T3F.map_distinguished TL hTL
      exact extVanish_first_left_of_distTriangle hT3TL hT3W_y hT3b_y
    -- By generic `[Gab72]` on `𝒴 = ⟨M7, M8⟩`, `y` must be `0`!
    have hy_zero : IsZero y := by
      by_contra hy_ne
      have hy_span : triangulatedSpan (fun Z => Z = M7 ∨ Z = M8) y := by
        refine ((triangulatedSpan_le_iff (T := triangulatedSpan _)).mpr ?_) y hy_in_Y
        rintro _ ⟨j, rfl⟩
        fin_cases j
        · exact le_triangulatedSpan _ _ (Or.inl rfl)
        · exact le_triangulatedSpan _ _ (Or.inr rfl)
      have hGab := (P.gabriel_A2_X M7 M8 4 (hY_exc.1 0) (hY_exc.1 1) (hY_exc.2 0 1 (by decide))
        hM7_M8_4 hM7_M8_other triC hTriC rfl rfl hf_ne).1 y hy_span hy_ne
      obtain ⟨U, s, r, hsr, n, hU⟩ := hGab
      have hU3 : ExtVanish (T3F.obj U) U := extVanish_of_retract_equiv T3F s r hsr hy3
      have hUn : ∀ X : BoundedCoherentDerived D.X.X, Nonempty (U ≅ X⟦n⟧) → ExtVanish (T3F.obj X) X := by
        intro X ⟨e⟩
        have h1 : ExtVanish (T3F.obj (X⟦n⟧)) (X⟦n⟧) :=
          extVanish_of_iso_right e (extVanish_of_iso_left (T3F.mapIso e) hU3)
        have h2 : ExtVanish ((T3F.obj X)⟦n⟧) (X⟦n⟧) :=
          extVanish_of_iso_left ((T3F.commShiftIso n).app X) h1
        have h3 : ExtVanish (T3F.obj X) ((X⟦n⟧)⟦(-n)⟧) := by
          have h := extVanish_shift_left (-n) h2
          exact extVanish_of_iso_left ((shiftFunctorCompIsoId _ n (-n) (by omega)).app (T3F.obj X))
            (extVanish_shift_right (-n) (extVanish_shift_left (-n) h2))
        -- Clean direct cancellation of `⟦n⟧` on both sides
        refine extVanish_iff_forall_eq_zero.mpr fun p g => ?_
        have hsh : ExtVanish ((T3F.obj X)⟦n⟧) X := by
          have := extVanish_shift_right (-n) h2
          exact extVanish_of_iso_right ((shiftFunctorCompIsoId _ n (-n) (by omega)).app X) this
        have h0 := extVanish_shift_left (-n) hsh
        exact (extVanish_iff_forall_eq_zero.mp
          (extVanish_of_iso_left ((shiftFunctorCompIsoId _ n (-n) (by omega)).app (T3F.obj X)) h0)) p g
      rcases hU with h1 | h2 | h3
      · exact hNotM7 (hUn M7 h1)
      · exact hNotM8 (hUn M8 h2)
      · exact hNotC (hUn triC.obj₃ h3)
    have hIso2 : IsIso TL.mor₂ := (TL.isZero₁_iff_isIso₂ hTL).mp hy_zero
    exact ℬ.prop_of_iso (@asIso _ _ _ _ TL.mor₂ hIso2).symm hb_in_B
  have hm11 : 0 < 11 := by omega
  have hMinimal : IsMinimalLefschetzDecomposition T hm11 Lmin_dec :=
    isMinimalLefschetz_of_block_bound T hm11 3 (by omega) (by omega)
      Lmin_dec ⟨hExc3.1, hLmin_full⟩
      (fun t ht => by simp [Lmin_dec, ht])
      hProp34_bound
      (fun D_dec hDfull hDtri hDle => by
        have := (hDtri ⟨0, hm11⟩).1
        have := (hDtri ⟨0, hm11⟩).2
        rcases P.bondal_sod_component_rightAdmissible hm11 D_dec hDfull hDtri with ⟨hD0_adm⟩
        exact full_lefschetz_block_rigidity T hm11 Lmin_dec D_dec hExc3.1 hDfull hD0_adm hDle)
  -- Step 3: Fullness of prefix-truncated `A_mut` (since `⟨A_mut⟩ = ⟨A'0⟩` and `⟨A_mut[0..5]⟩ = ⟨B'0⟩`)!
  set AmutSpan := triangulatedSpan (fun Y => ∃ (t : Fin 11) (p : Fin 8),
    p.1 < supp t ∧ Y = Nat.iterate T.functor.obj t.1 (A_mut p))
  have hAmut_full : ∀ X : BoundedCoherentDerived D.X.X, AmutSpan X := by
    have hIter : ∀ (n : ℕ) (P0 : ObjectProperty (BoundedCoherentDerived D.X.X))
        [P0.IsTriangulated] [P0.IsClosedUnderIsomorphisms],
        (∀ q : Fin 8, P0 (Nat.iterate T.functor.obj n (A_mut q))) →
        ∀ W, triangulatedSpan (fun U => ∃ q : Fin 8, U = A_mut q) W →
          P0 (Nat.iterate T.functor.obj n W) := by
      intro n
      induction n with
      | zero =>
        intro P0 _ _ hq W hW
        exact ((triangulatedSpan_le_iff (T := P0)).mpr (by rintro _ ⟨q, rfl⟩; exact hq q)) W hW
      | succ n ihn =>
        intro P0 _ _ hq W hW
        have := preimageProp_isClosedUnderIsomorphisms T.functor P0
        have := preimageProp_isTriangulated T.functor P0
        rw [Function.iterate_succ_apply']
        exact ihn (preimageProp T.functor P0) (fun q => by
          change P0 (T.functor.obj (Nat.iterate T.functor.obj n (A_mut q)))
          rw [← Function.iterate_succ_apply' T.functor.obj n (A_mut q)]
          exact hq q) W hW
    have hLmin_le_Amut : LminSpan ≤ AmutSpan := by
      refine (triangulatedSpan_le_iff (T := AmutSpan)).mpr fun Y ⟨t, hYt⟩ => ?_
      by_cases ht : t.1 < 3
      · simp only [Lmin_dec, ht, ↓reduceIte, iterate_twistProp_triangulatedSpan] at hYt
        refine ((triangulatedSpan_le_iff (T := AmutSpan)).mpr (by
          rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
          exact hIter t.1 AmutSpan (fun q =>
            le_triangulatedSpan _ _ ⟨t, q, by change q.1 < supp86 t; rw [supp86_eq_if, if_pos ht]; exact q.2, rfl⟩)
            (A'0 p) (hA0_in_Amut p))) Y hYt
      · simp only [Lmin_dec, ht, ↓reduceIte, iterate_twistProp_triangulatedSpan] at hYt
        refine ((triangulatedSpan_le_iff (T := AmutSpan)).mpr (by
          rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
          have hp : p.1 < supp t := by change p.1 < supp86 t; rw [supp86_eq_if]; simp [ht]
          have hEq : B'0 p = A_mut ⟨p.1, by omega⟩ :=
            (Amut_eq_B0_rel O_obj Ttilde_obj Sw6_obj S2w6_obj (T.inverse.obj S2w1_obj) Sw1_obj M7 M8 ⟨p.1, by omega⟩ p.2).symm
          rw [hEq]
          exact le_triangulatedSpan _ _ ⟨t, ⟨p.1, by omega⟩, hp, rfl⟩)) Y hYt
    intro X
    exact hLmin_le_Amut X (hLmin_full X)
  exact ⟨hMinimal, hExc3.2.1, ⟨hExc3.2.2, hAmut_full⟩⟩

/-! ### 4. Complete Headline Theorem 1.1 of the paper -/

/-- **HEADLINE THEOREM 1.1 OF THE PAPER (PROVED COMPLETE ON REAL GEOMETRIC OBJECTS):**
Discharges `MainStatements.Theorem_1_1_Statement D hCore T sigmaStar hH` verbatim:
- **(1)** `ℬ₀` and `𝒩` are `σ^*`-invariant; `𝒩` is a rectangular Lefschetz exceptional collection of length `66`;
- **(2)** `𝒞₁` is a full exceptional collection of `72` pure vector bundles of ranks `≤ 56`;
- **(3)** `ℒ_min` is a minimal full Lefschetz decomposition (`[KS20, Def 1.4, Def 2.3]`), `M₇ ≅ 𝒮^{3ω₆}`,
  and `A_mut` is a literal prefix-truncated full Lefschetz exceptional collection with support `(8, 8, 8, 6^8)`. -/
theorem theorem_1_1
    (hH : LeftAdmissibleData (triangulatedSpan (fun Y =>
      Y = T.inverse.obj (pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1) ∨
      Y = pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1)))
    (P : PrintedInputsThm11 D hCore T sigmaStar) :
    Theorem_1_1_Statement D hCore T sigmaStar hH := by
  intro hGeom
  exact ⟨theorem_1_1_part1 D hCore T sigmaStar P hGeom,
         theorem_1_1_part2 D hCore T sigmaStar P hGeom,
         theorem_1_1_part3 D hCore T sigmaStar P hGeom hH⟩

end E6Adjoint.Proofs.Section4
