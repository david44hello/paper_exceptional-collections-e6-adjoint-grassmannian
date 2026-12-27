-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Combinatorics.Defs.BBW

@[expose] public section

/-!
# The `Ext` tables printed in Lemma 3.1(3), Lemma 3.1(4) and Proposition 5.3

Each table gives the nonzero `Ext^•` as a list of pairs `(degree, highest weight)`; `𝕜` is the
representation with highest weight `0`.
-/

namespace E6Adjoint.Combinatorics

/-- The nonzero `Ext^•(𝒮^{aω₁}(t), 𝒮^{bω₁})` listed in Lemma 3.1(3) (for `a, b ∈ {1, 2, 3}`,
`0 ≤ t ≤ 10`): `Hom = V((b-a)ω₁)` at `t = 0`, `a ≤ b`; `Ext⁶ = 𝕜` at `a = b = 3`, `t = 3`;
`Ext¹⁵ = 𝕜` at `a = b = 3`, `t = 8`; zero otherwise. -/
def lemma_3_1_3_expected (a b : ℕ) (t : ℤ) : Option (List (ℕ × Wt)) :=
  if t = 0 ∧ a ≤ b then some [(0, mk ((b : ℤ) - a) 0 0 0 0 0)]
  else if a = 3 ∧ b = 3 ∧ t = 3 then some [(6, 0)]
  else if a = 3 ∧ b = 3 ∧ t = 8 then some [(15, 0)]
  else some []

/-- The nonzero `Ext^•(𝒮^{aω₁}(t), 𝒮^{bω₆})` listed in Lemma 3.1(4): `Ext⁴, Ext¹⁰, Ext¹¹, Ext¹⁷ = 𝕜`
at `a = b = 3` and `t = 2, 5, 6, 9`; zero otherwise. -/
def lemma_3_1_4_expected (a b : ℕ) (t : ℤ) : Option (List (ℕ × Wt)) :=
  if a = 3 ∧ b = 3 ∧ t = 2 then some [(4, 0)]
  else if a = 3 ∧ b = 3 ∧ t = 5 then some [(10, 0)]
  else if a = 3 ∧ b = 3 ∧ t = 6 then some [(11, 0)]
  else if a = 3 ∧ b = 3 ∧ t = 9 then some [(17, 0)]
  else some []

/-- The two rows of the table of Proposition 5.3, `k = 0, …, 11`:
`Ext^•(τᵏE, E) = Ext^•(𝒮^{3ω₁}(k), 𝒮^{3ω₁})` and `Ext^•(τᵏF, E) = Ext^•(𝒮^{3ω₆}(k), 𝒮^{3ω₁})`. -/
def prop_5_3_expected (k : ℕ) : Option (List (ℕ × Wt)) × Option (List (ℕ × Wt)) :=
  match k with
  | 0 => (some [(0, 0)], some [])
  | 2 => (some [], some [(4, 0)])
  | 3 => (some [(6, 0)], some [])
  | 5 => (some [], some [(10, 0)])
  | 6 => (some [], some [(11, 0)])
  | 8 => (some [(15, 0)], some [])
  | 9 => (some [], some [(17, 0)])
  | 11 => (some [(21, 0)], some [])
  | _ => (some [], some [])

end E6Adjoint.Combinatorics
