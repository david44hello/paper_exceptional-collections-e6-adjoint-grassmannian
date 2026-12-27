-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Combinatorics.Defs.Collection
public import E6Adjoint.Combinatorics.Defs.Tables
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The critical twists, the Gram matrix and the residual profiles

For the dimension checks, expanding the Cartan norm before filtering the box makes
the positive-root computation small enough to share across the three formulas.
-/

namespace E6Adjoint.Combinatorics

-- The long products of finite decidable propositions exceed the default instance size.
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

private theorem norm_formula (c : Wt) :
    rootNorm c = 2 * (c 0 * (c 0 - c 2) + c 1 * (c 1 - c 3) + c 2 * (c 2 - c 3) +
      c 3 * (c 3 - c 4) + c 4 * (c 4 - c 5) + c 5 * c 5) := by
  simp [rootNorm, Fin.sum_univ_succ, cartan]
  ring

/-- Compute the filtered list only once for all the Weyl dimension evaluations. -/
private theorem positiveRootList : posRoots = [
    mk 0 0 0 0 0 1,
    mk 0 0 0 0 1 0,
    mk 0 0 0 0 1 1,
    mk 0 0 0 1 0 0,
    mk 0 0 0 1 1 0,
    mk 0 0 0 1 1 1,
    mk 0 0 1 0 0 0,
    mk 0 0 1 1 0 0,
    mk 0 0 1 1 1 0,
    mk 0 0 1 1 1 1,
    mk 0 1 0 0 0 0,
    mk 0 1 0 1 0 0,
    mk 0 1 0 1 1 0,
    mk 0 1 0 1 1 1,
    mk 0 1 1 1 0 0,
    mk 0 1 1 1 1 0,
    mk 0 1 1 1 1 1,
    mk 0 1 1 2 1 0,
    mk 0 1 1 2 1 1,
    mk 0 1 1 2 2 1,
    mk 1 0 0 0 0 0,
    mk 1 0 1 0 0 0,
    mk 1 0 1 1 0 0,
    mk 1 0 1 1 1 0,
    mk 1 0 1 1 1 1,
    mk 1 1 1 1 0 0,
    mk 1 1 1 1 1 0,
    mk 1 1 1 1 1 1,
    mk 1 1 1 2 1 0,
    mk 1 1 1 2 1 1,
    mk 1 1 1 2 2 1,
    mk 1 1 2 2 1 0,
    mk 1 1 2 2 1 1,
    mk 1 1 2 2 2 1,
    mk 1 1 2 3 2 1,
    mk 1 2 2 3 2 1] := by
  unfold posRoots
  simp only [norm_formula]
  decide +kernel

theorem lemma_3_2_bbw_proof : extProfile [mk 0 (-2) 0 1 0 0] = some [(1, 0)] := by
  decide +kernel

theorem lemma_3_3_bbw_proof (k : Fin 3) :
    extIrr (.S1 (k + 1), -(k : ℤ)) (.O, 0) = some [] ∧
    extIrr (.S1 (k + 1), -(k : ℤ)) (.O, 1) = some [(0, mk 0 0 0 0 0 ((k : ℤ) + 1))] ∧
    extIrr (.S6 (k + 1), -(k : ℤ)) (.O, 0) = some [] ∧
    extIrr (.S6 (k + 1), -(k : ℤ)) (.O, 1) = some [(0, mk ((k : ℤ) + 1) 0 0 0 0 0)] ∧
    dimE6 (mk 0 0 0 0 0 ((k : ℤ) + 1)) = ![(27 : ℚ), 351, 3003] k := by
  unfold dimE6
  rw [positiveRootList]
  revert k
  decide +kernel

theorem prop_3_4_gram_proof :
    extIrr (.S6 3, 3) (.S6 3, 0) = some [(6, 0)] ∧
    extIrr (.S6 3, 3) (.S1 3, -2) = some [(10, 0)] ∧
    extIrr (.S1 3, 1) (.S6 3, 0) = some [] ∧
    extIrr (.S1 3, 1) (.S1 3, -2) = some [(6, 0)] ∧
    extIrr (.S6 3, 0) (.S1 3, -2) = some [(4, 0)] ∧
    extIrr (.S1 3, -2) (.S1 2, -1) = some [(0, mk 0 0 0 0 0 1)] ∧ dimE6 (mk 0 0 0 0 0 1) = 27 := by
  unfold dimE6
  rw [positiveRootList]
  decide +kernel

theorem lemma_5_1_bbw_proof :
    (∀ t : Fin 11, ∀ K ∈ ([.O, .S1 1, .S6 1, .S1 2, .S6 2] : List Kind),
      extIrr (K, (t : ℤ)) (.S1 3, -1) = some [] ∧ extIrr (K, (t : ℤ)) (.S6 3, -1) = some []) ∧
    extIrr (.S1 3, -1) (.S6 3, -1) = some [] ∧ extIrr (.S6 3, -1) (.S1 3, -1) = some [] := by
  decide +kernel

theorem prop_5_3_table_proof (k : Fin 12) :
    extIrr (.S1 3, (k : ℤ)) (.S1 3, 0) = (prop_5_3_expected k).1 ∧
    extIrr (.S6 3, (k : ℤ)) (.S1 3, 0) = (prop_5_3_expected k).2 ∧
    extIrr (.S6 3, (k : ℤ)) (.S6 3, 0) =
      (prop_5_3_expected k).1.map (List.map fun p => (p.1, sigma p.2)) ∧
    extIrr (.S1 3, (k : ℤ)) (.S6 3, 0) = (prop_5_3_expected k).2 := by
  revert k
  decide +kernel

theorem prop_5_4_bbw_proof :
    (∀ K ∈ ([.O, .S1 1, .S6 1, .S6 2] : List Kind), extIrr (.S1 3, -1) (K, 0) = some []) ∧
    extIrr (.S1 3, -1) (.S1 2, 0) = some [(0, mk 0 0 0 0 0 1)] ∧
    extIrr (.S6 2, 0) (.S1 3, 0) = some [] ∧
    extIrr (.S1 2, 0) (.S1 3, 0) = some [(0, mk 1 0 0 0 0 0)] ∧
    extIrr (.S1 3, -1) (.S1 3, 0) = some [(0, mk 1 0 0 0 0 1), (0, mk 0 1 0 0 0 0)] ∧
    dimE6 (mk 1 0 0 0 0 0) * dimE6 (mk 0 0 0 0 0 1) =
      dimE6 (mk 1 0 0 0 0 1) + dimE6 (mk 0 1 0 0 0 0) + 1 ∧
    dimE6 (mk 1 0 0 0 0 1) = 650 ∧ dimE6 (mk 0 1 0 0 0 0) = 78 := by
  unfold dimE6
  rw [positiveRootList]
  decide +kernel

end E6Adjoint.Combinatorics
