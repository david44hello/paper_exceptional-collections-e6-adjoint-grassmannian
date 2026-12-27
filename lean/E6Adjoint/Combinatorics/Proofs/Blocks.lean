-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Combinatorics.Defs.Collection
public import Mathlib.Data.List.Perm.Basic

@[expose] public section

/-!
# The ordering and the two Lefschetz blocks

The permutation checks use the concrete lists, including the out-of-order twists in the
initial part of the full collection.
-/

namespace E6Adjoint.Combinatorics

theorem thm_1_1_1_sigma_invariant_proof :
    (B0.map Kind.sigma).Perm B0 ∧ (N66.map fun x => (x.1.sigma, x.2)).Perm N66 := by
  decide +kernel

theorem thm_1_1_2_objects_proof : C1.length = 72 ∧ C1.Nodup ∧ C1.Perm (N66 ++ extras) := by
  decide +kernel

theorem thm_1_1_3_blocks_proof :
    Lmin.map List.length = [8, 8, 8, 6, 6, 6, 6, 6, 6, 6, 6] ∧
    Lmin.flatten.Perm LminSpec ∧ LminSpec.Nodup := by
  decide +kernel

end E6Adjoint.Combinatorics
