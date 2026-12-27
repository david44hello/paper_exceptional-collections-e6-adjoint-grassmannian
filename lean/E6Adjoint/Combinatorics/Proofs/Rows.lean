-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Combinatorics.Proofs.Koszul
public import E6Adjoint.Combinatorics.Proofs.RootData
public import Mathlib.Data.List.Perm.Basic

@[expose] public section

/-!
# The weights, ranks and target marks in Appendix A

Distinct numerical codes imply distinct weights even without a global bound
on the coordinates. For the ranks, use the checked list of positive Levi roots.
-/

namespace E6Adjoint.Combinatorics

set_option maxRecDepth 20000
set_option maxHeartbeats 550000

private def code (w : Wt) : ℤ :=
  w 1 + 16 * (w 0 + 8 * (w 2 + 8 * (w 3 + 8 * (w 4 + 8 * w 5))))

private theorem distinctWeights : (certTable.map CertRow.wt).Nodup := by
  apply List.Nodup.of_map code
  decide +kernel

private theorem allRanks :
    ∀ r ∈ certTable, LDom r.wt = true ∧ rankL r.wt = r.rank := by
  rw [rootData_rankL_eq]
  decide +kernel

private theorem markedWeights :
    ((certTable.filter CertRow.target).map CertRow.wt).Perm (KO ++ KU ++ KT).dedup := by
  simp only [KU, KT, tensorMinuscule, leviOrbit_twist]
  rw [RuleEval.orbit_eq]
  decide +kernel

theorem appA_table_proof :
    certTable.length = 352 ∧ (certTable.map CertRow.wt).Nodup ∧
    (∀ r ∈ certTable, LDom r.wt = true ∧ rankL r.wt = r.rank) ∧
    ((certTable.filter CertRow.target).map CertRow.wt).Perm (KO ++ KU ++ KT).dedup ∧
    (certTable.filter fun r => r.round = 0).length = 81 := by
  exact ⟨by decide +kernel, distinctWeights, allRanks, markedWeights, by decide +kernel⟩

end E6Adjoint.Combinatorics
