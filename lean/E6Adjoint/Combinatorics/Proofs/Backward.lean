-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Combinatorics.Defs.Collection

@[expose] public section

/-!
# The backward pairs of Proposition 3.4

Twisting both objects by the same amount preserves the list of weights. We first check
a table indexed by two bundle kinds and a twist difference, then check that each pair
in each ordering uses an entry of that table. At differences 11 and 12 the boundary
condition chooses the test cases by symmetry. Bott's algorithm checks those actual
differences again, without a duality assumption. The test skips pairs involving the
tangent extension, as prescribed by `irreducibleBackwardVanish`.
-/

namespace E6Adjoint.Combinatorics

set_option maxHeartbeats 500000
set_option maxRecDepth 8000

private def smallKinds : List Kind := B0 ++ [.S1 3, .S6 3]

private def exponent : Kind → ℕ
  | .O | .T => 0
  | .S1 a | .S6 a => a

private def oppositeEnds : Kind → Kind → Bool
  | .S1 _, .S6 _ | .S6 _, .S1 _ => true
  | _, _ => false

/-- Vanishing tests at twists from -2 to 0. -/
private def boundary (x y : Kind) (d : ℤ) : Bool :=
  let a := exponent x
  let b := exponent y
  if d == 0 then decide (a > b) || oppositeEnds x y
  else ((a == 2 && d == -1) || a == 3) &&
    (b == 0 || oppositeEnds x y || (a == 3 && b == 1 && d == -1))

private def window (x y : Kind) (d : ℤ) : Bool :=
  if x == Kind.T || y == Kind.T then true
  else if d ≤ 0 then boundary x y d
  else if 11 ≤ d then boundary y x (11 - d)
  else if exponent x == 3 && exponent y == 3 then
    if oppositeEnds x y then !([2, 5, 6, 9].contains d)
    else !([3, 8].contains d)
  else true

private def twists : List ℤ := (List.range 15).map fun (n : ℕ) => (n : ℤ) - 2

private def table (x y : Kind) : Bool :=
  twists.all fun d => !window x y d ||
    (extSummands (x, d) (y, 0)).all (fun s => decide (extProfile s = some []))

private theorem normalize (x y : Kind) (s t : ℤ) :
    extSummands (x, s) (y, t) = extSummands (x, s - t) (y, 0) := by
  have rev : 0 - (s - t) = t - s := by omega
  cases x <;> cases y <;> simp [extSummands, rev]

private theorem checkedTable :
    smallKinds.all (fun x => smallKinds.all (table x)) = true := by
  decide +kernel

private def inRange (x y : Obj) : Bool :=
  smallKinds.contains x.1 && smallKinds.contains y.1 && twists.contains (x.2 - y.2) &&
    window x.1 y.1 (x.2 - y.2)

private theorem pairOK (x y : Obj) (h : inRange x y = true) :
    (extSummands x y).all (fun s => decide (extProfile s = some [])) = true := by
  rcases x with ⟨kx, sx⟩
  rcases y with ⟨ky, sy⟩
  simp only [inRange, Bool.and_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨hx, hy⟩, ht⟩, hw⟩ := h
  have hxy := List.all_eq_true.mp (List.all_eq_true.mp checkedTable kx hx) ky hy
  have hc := List.all_eq_true.mp hxy _ ht
  rw [normalize]
  simpa only [hw, Bool.not_true, Bool.false_or] using hc

private theorem vanishing {rows : List Obj}
    (h : rows.Pairwise fun y x => inRange x y = true) :
    irreducibleBackwardVanish rows :=
  fun i j hij => pairOK _ _ (h.rel_getElem_of_lt i.isLt j.isLt hij)

theorem prop_3_4_irreducible_pairs_proof :
    irreducibleBackwardVanish C1 ∧ irreducibleBackwardVanish Lmin.flatten := by
  constructor <;> apply vanishing <;> decide +kernel

end E6Adjoint.Combinatorics
