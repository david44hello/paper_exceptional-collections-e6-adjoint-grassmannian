-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# The root system of `E₆` in fundamental-weight coordinates

Bourbaki numbering of the Dynkin diagram of `E₆`:

```
        2
        |
1 - 3 - 4 - 5 - 6
```

A weight `λ = a₁ω₁ + ⋯ + a₆ω₆` is the function `Fin 6 → ℤ` whose coordinate `i` (counted from `0`)
is `a_{i+1}`. So coordinate `1` is `a₂`, the coefficient of `ω₂`; for the variety
`X = E₆/P₂` it is the twist by `𝒪_X(1)`.

* `cartan`: the Cartan matrix (`2` on the diagonal, `-1` on the five edges, `0` otherwise).
* `alpha i`: the simple root `α_{i+1}`, written in fundamental weights (row `i` of `cartan`).
* `refl i`: the simple reflection `s_{i+1} μ = μ - ⟨μ, α_{i+1}^∨⟩ α_{i+1}`, where
  `⟨μ, α_{i+1}^∨⟩ = μ i`.
* `rho = ω₁ + ⋯ + ω₆`.
* `sigma`: the diagram automorphism `1 ↔ 6`, `3 ↔ 5`.
* `posRoots`: the positive roots, written in simple roots: the nonzero vectors `c` with
  coordinates in `{0, 1, 2, 3}` and `(c, c) = 2` for the form given by the Cartan matrix
  (`E₆` is simply laced, so the roots are the root-lattice vectors of norm `2`).
* `leviRoots`: the positive roots with zero `α₂`-coefficient: the positive roots of the Levi
  factor of `P₂`, of type `A₅` on the nodes `1, 3, 4, 5, 6`.
* `weylDim R λ = ∏_{β ∈ R} ⟨λ + ρ, β^∨⟩ / ⟨ρ, β^∨⟩`: Weyl's dimension formula.
  `weylDim posRoots λ` is `dim V(λ)` for the group `E₆`; `weylDim leviRoots λ` is the rank of the
  irreducible homogeneous bundle `𝒮^λ` on `X`.
-/

namespace E6Adjoint.Combinatorics

/-- A weight of `E₆` in the basis of fundamental weights (coordinate `i` = coefficient of
`ω_{i+1}`). Also used for vectors in the basis of simple roots. -/
abbrev Wt := Fin 6 → ℤ

/-- The weight `a₁ω₁ + a₂ω₂ + a₃ω₃ + a₄ω₄ + a₅ω₅ + a₆ω₆`. -/
def mk (a₁ a₂ a₃ a₄ a₅ a₆ : ℤ) : Wt := ![a₁, a₂, a₃, a₄, a₅, a₆]

/-- The Cartan matrix of `E₆` in Bourbaki numbering (edges `{1,3}, {3,4}, {4,5}, {5,6}, {2,4}`). -/
def cartan : Fin 6 → Fin 6 → ℤ :=
  ![![ 2,  0, -1,  0,  0,  0],
    ![ 0,  2,  0, -1,  0,  0],
    ![-1,  0,  2, -1,  0,  0],
    ![ 0, -1, -1,  2, -1,  0],
    ![ 0,  0,  0, -1,  2, -1],
    ![ 0,  0,  0,  0, -1,  2]]

/-- The fundamental weight `ω_{i+1}`. -/
def omega (i : Fin 6) : Wt := fun j => if j = i then 1 else 0

/-- The simple root `α_{i+1}` in fundamental-weight coordinates. -/
def alpha (i : Fin 6) : Wt := fun j => cartan i j

/-- `ρ = ω₁ + ⋯ + ω₆`. -/
def rho : Wt := fun _ => 1

/-- The simple reflection `s_{i+1}`: `s_{i+1} μ = μ - μ_i α_{i+1}`. -/
def refl (i : Fin 6) (μ : Wt) : Wt := fun j => μ j - μ i * cartan i j

/-- The diagram automorphism `σ` of `E₆` (`1 ↔ 6`, `3 ↔ 5`, fixing `2` and `4`). -/
def sigma (μ : Wt) : Wt := ![μ 5, μ 1, μ 4, μ 3, μ 2, μ 0]

/-- The twist by `𝒪_X(t)`: add `t ω₂`. -/
def twist (t : ℤ) (μ : Wt) : Wt := fun j => if j = 1 then μ j + t else μ j

/-- The vector `c₁α₁ + ⋯ + c₆α₆` (given in simple-root coordinates) in fundamental-weight
coordinates. -/
def ofRootCoords (c : Wt) : Wt := fun j => ∑ i : Fin 6, c i * cartan i j

/-- The pairing `⟨μ, β^∨⟩` of a weight `μ` with the coroot of `β = ∑ cᵢαᵢ` (simply laced, so
`β^∨ = ∑ cᵢαᵢ^∨`). -/
def pair (μ c : Wt) : ℤ := ∑ i : Fin 6, c i * μ i

/-- The norm `(c, c) = ∑ᵢⱼ cᵢ A_{ij} cⱼ` of `∑ cᵢαᵢ`. -/
def rootNorm (c : Wt) : ℤ := ∑ i : Fin 6, ∑ j : Fin 6, c i * cartan i j * c j

/-- All vectors with coordinates in `{0, 1, 2, 3}`, in simple-root coordinates. -/
def box : List Wt :=
  (List.range 4).flatMap fun c₀ => (List.range 4).flatMap fun c₁ =>
  (List.range 4).flatMap fun c₂ => (List.range 4).flatMap fun c₃ =>
  (List.range 4).flatMap fun c₄ => (List.range 4).map fun c₅ =>
    ![(c₀ : ℤ), c₁, c₂, c₃, c₄, c₅]

/-- The positive roots of `E₆` in simple-root coordinates: nonzero vectors of `box` of norm `2`. -/
def posRoots : List Wt :=
  box.filter fun c => (List.finRange 6).any (fun i => c i ≠ 0) && rootNorm c = 2

/-- The positive roots of the Levi factor of `P₂` (type `A₅`): zero `α₂`-coefficient. -/
def leviRoots : List Wt := posRoots.filter fun c => c 1 = 0

/-- Weyl's dimension formula over a list `R` of positive roots:
`∏_{β ∈ R} ⟨λ + ρ, β^∨⟩ / ⟨ρ, β^∨⟩`. -/
def weylDim (R : List Wt) (lam : Wt) : ℚ :=
  (R.map fun c => ((pair (lam + rho) c : ℚ) / (pair rho c : ℚ))).prod

/-- `dim V(λ)` for `E₆` (Weyl's dimension formula). -/
def dimE6 (lam : Wt) : ℚ := weylDim posRoots lam

/-- The rank of the irreducible homogeneous bundle `𝒮^λ` on `X = E₆/P₂`: the dimension of the
irreducible representation of the Levi factor (type `A₅`) with highest weight `λ`. -/
def rankL (lam : Wt) : ℚ := weylDim leviRoots lam

/-- `λ` is dominant for the Levi factor of `P₂`: `a₁, a₃, a₄, a₅, a₆ ≥ 0`. -/
def LDom (lam : Wt) : Bool := (List.finRange 6).all fun i => i = 1 || decide (0 ≤ lam i)

end E6Adjoint.Combinatorics
