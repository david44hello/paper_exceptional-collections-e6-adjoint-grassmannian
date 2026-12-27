-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Combinatorics.Defs.Checks

@[expose] public section

/-!
# The minuscule orbits in the verification table

The same small Levi orbits enter many products. Evaluate them once, checking both
their coordinates and their order by reduction of the original reflection algorithm.
-/

namespace E6Adjoint.Combinatorics

namespace RuleEval

set_option maxHeartbeats 600000
set_option maxRecDepth 16000

/-- The ten orbits used in the rule table, with the original expression for any other input. -/
def orbit (v : Wt) : List Wt :=
  if v = mk 0 (-1) 0 1 0 0 then
    [mk 0 2 0 (-1) 0 0,
     mk 0 1 (-1) 1 (-1) 0,
     mk 0 1 (-1) 0 1 (-1),
     mk (-1) 1 1 0 (-1) 0,
     mk 0 1 (-1) 0 0 1,
     mk (-1) 1 1 (-1) 1 (-1),
     mk 1 1 0 0 (-1) 0,
     mk (-1) 1 1 (-1) 0 1,
     mk (-1) 0 0 1 0 (-1),
     mk 1 1 0 (-1) 1 (-1),
     mk (-1) 0 0 1 (-1) 1,
     mk 1 1 0 (-1) 0 1,
     mk 1 0 (-1) 1 0 (-1),
     mk (-1) 0 0 0 1 0,
     mk 1 0 (-1) 1 (-1) 1,
     mk 0 0 1 0 0 (-1),
     mk 1 0 (-1) 0 1 0,
     mk 0 0 1 0 (-1) 1,
     mk 0 0 1 (-1) 1 0,
     mk 0 (-1) 0 1 0 0] else
  if v = mk 0 (-2) 0 1 0 0 then
    [mk 0 1 0 (-1) 0 0,
     mk 0 0 (-1) 1 (-1) 0,
     mk 0 0 (-1) 0 1 (-1),
     mk (-1) 0 1 0 (-1) 0,
     mk 0 0 (-1) 0 0 1,
     mk (-1) 0 1 (-1) 1 (-1),
     mk 1 0 0 0 (-1) 0,
     mk (-1) 0 1 (-1) 0 1,
     mk (-1) (-1) 0 1 0 (-1),
     mk 1 0 0 (-1) 1 (-1),
     mk (-1) (-1) 0 1 (-1) 1,
     mk 1 0 0 (-1) 0 1,
     mk 1 (-1) (-1) 1 0 (-1),
     mk (-1) (-1) 0 0 1 0,
     mk 1 (-1) (-1) 1 (-1) 1,
     mk 0 (-1) 1 0 0 (-1),
     mk 1 (-1) (-1) 0 1 0,
     mk 0 (-1) 1 0 (-1) 1,
     mk 0 (-1) 1 (-1) 1 0,
     mk 0 (-2) 0 1 0 0] else
  if v = mk 1 (-1) 0 0 0 0 then
    [mk 0 0 0 0 0 (-1),
     mk 0 0 0 0 (-1) 1,
     mk 0 0 0 (-1) 1 0,
     mk 0 (-1) (-1) 1 0 0,
     mk (-1) (-1) 1 0 0 0,
     mk 1 (-1) 0 0 0 0] else
  if v = mk 1 0 0 0 0 0 then
    [mk 0 1 0 0 0 (-1),
     mk 0 1 0 0 (-1) 1,
     mk 0 1 0 (-1) 1 0,
     mk 0 0 (-1) 1 0 0,
     mk (-1) 0 1 0 0 0,
     mk 1 0 0 0 0 0] else
  if v = mk 0 (-1) 0 0 0 1 then
    [mk (-1) 0 0 0 0 0,
     mk 1 0 (-1) 0 0 0,
     mk 0 0 1 (-1) 0 0,
     mk 0 (-1) 0 0 1 (-1),
     mk 0 (-1) 0 1 (-1) 0,
     mk 0 (-1) 0 0 0 1] else
  if v = mk 0 0 0 0 0 1 then
    [mk (-1) 1 0 0 0 0,
     mk 1 1 (-1) 0 0 0,
     mk 0 1 1 (-1) 0 0,
     mk 0 0 0 0 1 (-1),
     mk 0 0 0 1 (-1) 0,
     mk 0 0 0 0 0 1] else
  if v = mk 0 (-1) 0 0 1 0 then
    [mk 0 1 (-1) 0 0 0,
     mk (-1) 1 1 (-1) 0 0,
     mk (-1) 0 0 1 (-1) 0,
     mk 1 1 0 (-1) 0 0,
     mk (-1) 0 0 0 1 (-1),
     mk 1 0 (-1) 1 (-1) 0,
     mk (-1) 0 0 0 0 1,
     mk 1 0 (-1) 0 1 (-1),
     mk 0 0 1 0 (-1) 0,
     mk 1 0 (-1) 0 0 1,
     mk 0 0 1 (-1) 1 (-1),
     mk 0 0 1 (-1) 0 1,
     mk 0 (-1) 0 1 0 (-1),
     mk 0 (-1) 0 1 (-1) 1,
     mk 0 (-1) 0 0 1 0] else
  if v = mk 0 (-1) 1 0 0 0 then
    [mk 0 1 0 0 (-1) 0,
     mk 0 1 0 (-1) 1 (-1),
     mk 0 1 0 (-1) 0 1,
     mk 0 0 (-1) 1 0 (-1),
     mk 0 0 (-1) 1 (-1) 1,
     mk (-1) 0 1 0 0 (-1),
     mk 0 0 (-1) 0 1 0,
     mk (-1) 0 1 0 (-1) 1,
     mk 1 0 0 0 0 (-1),
     mk (-1) 0 1 (-1) 1 0,
     mk 1 0 0 0 (-1) 1,
     mk (-1) (-1) 0 1 0 0,
     mk 1 0 0 (-1) 1 0,
     mk 1 (-1) (-1) 1 0 0,
     mk 0 (-1) 1 0 0 0] else
  if v = mk 0 0 1 0 0 0 then
    [mk 0 2 0 0 (-1) 0,
     mk 0 2 0 (-1) 1 (-1),
     mk 0 2 0 (-1) 0 1,
     mk 0 1 (-1) 1 0 (-1),
     mk 0 1 (-1) 1 (-1) 1,
     mk (-1) 1 1 0 0 (-1),
     mk 0 1 (-1) 0 1 0,
     mk (-1) 1 1 0 (-1) 1,
     mk 1 1 0 0 0 (-1),
     mk (-1) 1 1 (-1) 1 0,
     mk 1 1 0 0 (-1) 1,
     mk (-1) 0 0 1 0 0,
     mk 1 1 0 (-1) 1 0,
     mk 1 0 (-1) 1 0 0,
     mk 0 0 1 0 0 0] else
  if v = mk 0 (-2) 1 0 0 0 then
    [mk 0 0 0 0 (-1) 0,
     mk 0 0 0 (-1) 1 (-1),
     mk 0 0 0 (-1) 0 1,
     mk 0 (-1) (-1) 1 0 (-1),
     mk 0 (-1) (-1) 1 (-1) 1,
     mk (-1) (-1) 1 0 0 (-1),
     mk 0 (-1) (-1) 0 1 0,
     mk (-1) (-1) 1 0 (-1) 1,
     mk 1 (-1) 0 0 0 (-1),
     mk (-1) (-1) 1 (-1) 1 0,
     mk 1 (-1) 0 0 (-1) 1,
     mk (-1) (-2) 0 1 0 0,
     mk 1 (-1) 0 (-1) 1 0,
     mk 1 (-2) (-1) 1 0 0,
     mk 0 (-2) 1 0 0 0] else
  leviOrbit v

theorem orbit_eq : leviOrbit = orbit := by
  funext v
  unfold orbit
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  · rw [h0]
    decide +kernel
  · rw [h1]
    decide +kernel
  · rw [h2]
    decide +kernel
  · rw [h3]
    decide +kernel
  · rw [h4]
    decide +kernel
  · rw [h5]
    decide +kernel
  · rw [h6]
    decide +kernel
  · rw [h7]
    decide +kernel
  · rw [h8]
    decide +kernel
  · rw [h9]
    decide +kernel
  · rfl

end RuleEval

end E6Adjoint.Combinatorics
