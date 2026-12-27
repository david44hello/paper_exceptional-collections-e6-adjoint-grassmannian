-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Combinatorics.Defs.Checks

@[expose] public section

/-!
# The graded cohomology profiles of the tangent extension

The two critical terms are retained separately. The calculation concerns the three
associated graded pieces, before taking the connecting map of the extension.
-/

namespace E6Adjoint.Combinatorics

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 420000
set_option maxRecDepth 12000

theorem lemma_3_2_graded_proof :
    (∀ d : Fin 9, extProfile (fromGrT (mk 0 0 0 0 0 0) ((d : ℤ) + 1)) = some []) ∧
    (∀ d : Fin 8, extProfile (grTgrT ((d : ℤ) + 2)) = some []) := by
  decide +kernel

theorem lemma_3_3_graded_proof (k : Fin 3) :
    (∀ d : Fin 10, extProfile (fromGrT (mk ((k : ℤ) + 1) 0 0 0 0 0) ((d : ℤ) + 1)) = some [] ∧
      extProfile (fromGrT (mk 0 0 0 0 0 ((k : ℤ) + 1)) ((d : ℤ) + 1)) = some []) ∧
    (∀ e : Fin 13, 1 - (k : ℤ) ≤ (e : ℤ) - 2 →
      extProfile (toGrT (mk ((k : ℤ) + 1) 0 0 0 0 0) ((e : ℤ) - 2)) = some [] ∧
      extProfile (toGrT (mk 0 0 0 0 0 ((k : ℤ) + 1)) ((e : ℤ) - 2)) = some []) ∧
    extProfile (toGrT (mk ((k : ℤ) + 1) 0 0 0 0 0) (-(k : ℤ))) =
      some [(1, mk 0 0 0 0 0 ((k : ℤ) + 1)), (0, mk 0 0 0 0 0 ((k : ℤ) + 1))] ∧
    extProfile (toGrT (mk 0 0 0 0 0 ((k : ℤ) + 1)) (-(k : ℤ))) =
      some [(1, mk ((k : ℤ) + 1) 0 0 0 0 0), (0, mk ((k : ℤ) + 1) 0 0 0 0 0)] := by
  revert k
  decide +kernel

theorem lemma_5_1_graded_proof (d : Fin 11) :
    extProfile (fromGrT (mk 3 0 0 0 0 0) ((d : ℤ) + 1)) = some [] ∧
    extProfile (fromGrT (mk 0 0 0 0 0 3) ((d : ℤ) + 1)) = some [] := by
  revert d
  decide +kernel

end E6Adjoint.Combinatorics
