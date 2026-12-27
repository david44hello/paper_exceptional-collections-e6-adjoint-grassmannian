-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Combinatorics.Defs.BBW

@[expose] public section

/-!
# The Koszul target bundles of Proposition 4.1(3)

* `lamDual`: the weights of `Λ^j = Λ^j(𝒮^{ω₁∨})` for `j = 0, …, 6`, as printed in Section 2.1:
  `𝒪, 𝒮^{ω₆}(-1), 𝒮^{ω₅}(-2), 𝒮^{ω₄}(-3), 𝒮^{ω₃}(-3), 𝒮^{ω₁}(-3), 𝒪(-3)`.
* `grT`: the semisimplification `𝒪 ⊕ 𝒮^{ω₄}(-1) ⊕ 𝒪(1)` of `T̃_X` (Section 2.1).
* `KO`, `KU`, `KT`: the three families of Proposition 4.1(3), for `3 ≤ t ≤ 10`: the `Λ^j(t)`
  (`0 ≤ j ≤ 6`); the irreducible summands of `𝒮^{ω₁}(t) ⊗ Λ^j` (`0 ≤ j ≤ 6`); the irreducible
  summands of `gr(T̃_X)(t) ⊗ Λ^j` (`1 ≤ j ≤ 6`). Tensor products with a bundle whose Levi weight
  is minuscule (every `Λ^j`, `𝒮^{ω₁}`, `𝒮^{ω₄}`, and line bundles) are decomposed by
  `tensorMinuscule`. The lists may repeat weights.
-/

namespace E6Adjoint.Combinatorics

/-- The weights of `Λ^j(𝒮^{ω₁∨})`, `j = 0, …, 6` (Section 2.1). -/
def lamDual : List Wt :=
  [mk 0 0 0 0 0 0, mk 0 (-1) 0 0 0 1, mk 0 (-2) 0 0 1 0, mk 0 (-3) 0 1 0 0,
   mk 0 (-3) 1 0 0 0, mk 1 (-3) 0 0 0 0, mk 0 (-3) 0 0 0 0]

/-- The pieces `𝒪, 𝒮^{ω₄}(-1), 𝒪(1)` of `gr(T̃_X)` (Section 2.1). -/
def grT : List Wt := [mk 0 0 0 0 0 0, mk 0 (-1) 0 1 0 0, mk 0 1 0 0 0 0]

/-- The twists `t = 3, …, 10` of Proposition 4.1(3). -/
def kTwists : List ℤ := (List.range 8).map fun s => (s : ℤ) + 3

/-- `𝒦_𝒪`: the bundles `Λ^j(t)`, `3 ≤ t ≤ 10`, `0 ≤ j ≤ 6`. -/
def KO : List Wt := kTwists.flatMap fun t => lamDual.map (twist t)

/-- `𝒦_𝒰`: the irreducible summands of `𝒮^{ω₁}(t) ⊗ Λ^j`, `3 ≤ t ≤ 10`, `0 ≤ j ≤ 6`. -/
def KU : List Wt :=
  kTwists.flatMap fun t => lamDual.flatMap fun L => tensorMinuscule L (twist t (omega 0))

/-- `𝒦_{T̃}`: the irreducible summands of `gr(T̃_X)(t) ⊗ Λ^j`, `3 ≤ t ≤ 10`, `1 ≤ j ≤ 6`. -/
def KT : List Wt :=
  kTwists.flatMap fun t =>
    (lamDual.drop 1).flatMap fun L => grT.flatMap fun g => tensorMinuscule L (twist t g)

end E6Adjoint.Combinatorics
