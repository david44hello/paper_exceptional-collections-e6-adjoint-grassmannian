-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Combinatorics.Defs.Roots

@[expose] public section

/-!
# The Borel–Weil–Bott computation on `X = E₆/P₂`, and the weights the paper feeds into it

The Borel–Weil–Bott theorem (not formalized here) says: for an `L_{P₂}`-dominant weight `ν`, the
cohomology `H^•(X, 𝒮^ν)` vanishes if `ν + ρ` is singular (fixed by a reflection), and otherwise
is the representation `V(w(ν + ρ) - ρ)` in the single degree `ℓ(w)`, where `w(ν + ρ)` is
dominant. `bbw` computes this datum by Bott's algorithm: while some coordinate of `μ = ν + ρ` is
negative, apply the simple reflection at the first negative coordinate (each step lowers by one
the number of positive roots `β` with `⟨μ, β^∨⟩ < 0`, so the number of steps is `ℓ(w)`); if a
coordinate is ever `0`, then `μ` is fixed by that simple reflection, so it is singular.

* `bbw ν` is `singular`, or `regular d w` (cohomology `V(w)` in degree `d`), or `outOfFuel`
  (never reached for `E₆`, where `ℓ(w) ≤ 36`; kept so that no case is silently dropped).
* `extProfile L`: the nonzero cohomology of a direct sum `⊕_{ν ∈ L} 𝒮^ν`, as the list of pairs
  `(degree, highest weight)`, or `none` if some summand ran out of fuel.
* `homSame a b t`, `homOpp a b t`: the summands, printed in the proof of Lemma 3.1, of
  `(𝒮^{aω₁}(t))^∨ ⊗ 𝒮^{bω₁}` and `(𝒮^{aω₁}(t))^∨ ⊗ 𝒮^{bω₆}`, so that
  `Ext^•(𝒮^{aω₁}(t), 𝒮^{bω₁}) = H^•(X, ⊕ homSame a b t)` and likewise for `homOpp`.
* `dualL`: the duality formula of Section 2.1, and `w0L`: the longest element of the Weyl group
  of the Levi factor (type `A₅` on the chain `1 - 3 - 4 - 5 - 6`), as the reduced word
  `s₁ · s₃s₁ · s₄s₃s₁ · s₅s₄s₃s₁ · s₆s₅s₄s₃s₁` (the rightmost reflection acts first).
-/

namespace E6Adjoint.Combinatorics

/-- The outcome of the Borel–Weil–Bott computation for one weight. -/
inductive BBW where
  | singular
  | regular (deg : ℕ) (hw : Wt)
  | outOfFuel
  deriving DecidableEq

/-- The first coordinate of `μ` that is negative, if any. -/
def firstNeg (μ : Wt) : Option (Fin 6) := (List.finRange 6).find? fun i => decide (μ i < 0)

/-- Some coordinate of `μ` is zero. -/
def hasZero (μ : Wt) : Bool := (List.finRange 6).any fun i => decide (μ i = 0)

/-- Bott's algorithm on `μ = ν + ρ`, with `len` reflections done so far. -/
def bott : ℕ → ℕ → Wt → BBW
  | 0, _, _ => .outOfFuel
  | fuel + 1, len, μ =>
    if hasZero μ then .singular else
      match firstNeg μ with
      | none => .regular len (μ - rho)
      | some i => bott fuel (len + 1) (refl i μ)

/-- The Borel–Weil–Bott datum of the bundle `𝒮^ν` on `X = E₆/P₂`. -/
def bbw (ν : Wt) : BBW := bott 40 0 (ν + rho)

/-- The nonzero cohomology contributed by one Borel–Weil–Bott datum. -/
def cohomTerm : BBW → Option (List (ℕ × Wt))
  | .singular => some []
  | .regular d w => some [(d, w)]
  | .outOfFuel => none

/-- The nonzero cohomology `(degree, highest weight)` of `⊕_{ν ∈ L} 𝒮^ν`, in the order of `L`. -/
def extProfile (L : List Wt) : Option (List (ℕ × Wt)) :=
  (L.mapM fun ν => cohomTerm (bbw ν)).map List.flatten

/-- The summands of `(𝒮^{aω₁}(t))^∨ ⊗ 𝒮^{bω₁} = 𝒮^{aω₆}(-a-t) ⊗ 𝒮^{bω₁}`
(proof of Lemma 3.1): `𝒮^{(b-j)ω₁ + (a-j)ω₆}(-a-t+j)` for `0 ≤ j ≤ min(a, b)`. -/
def homSame (a b : ℕ) (t : ℤ) : List Wt :=
  (List.range (min a b + 1)).map fun j =>
    mk ((b : ℤ) - j) (-(a : ℤ) - t + j) 0 0 0 ((a : ℤ) - j)

/-- The summands of `(𝒮^{aω₁}(t))^∨ ⊗ 𝒮^{bω₆} = 𝒮^{aω₆}(-a-t) ⊗ 𝒮^{bω₆}`
(proof of Lemma 3.1): `𝒮^{(p-q)ω₆ + qω₅}(-a-t)` for `p + q = a + b`, `0 ≤ q ≤ min(a, b)`. -/
def homOpp (a b : ℕ) (t : ℤ) : List Wt :=
  (List.range (min a b + 1)).map fun q =>
    mk 0 (-(a : ℤ) - t) 0 0 q ((a : ℤ) + b - 2 * q)

/-- The paper's duality formula (Section 2.1):
`(𝒮^{(a₁,…,a₆)})^∨ = 𝒮^{(a₆, a₂', a₅, a₄, a₃, a₁)}`, `a₂' = -a₂ - a₁ - 2a₃ - 3a₄ - 2a₅ - a₆`. -/
def dualL (lam : Wt) : Wt :=
  mk (lam 5) (-lam 1 - lam 0 - 2 * lam 2 - 3 * lam 3 - 2 * lam 4 - lam 5) (lam 4) (lam 3) (lam 2) (lam 0)

/-- The reduced word of the longest element of the Weyl group of type `A₅` on the chain
`1 - 3 - 4 - 5 - 6`, as coordinates `0, 2, 3, 4, 5`, listed left to right. -/
def w0LWord : List (Fin 6) := [0, 2, 0, 3, 2, 0, 4, 3, 2, 0, 5, 4, 3, 2, 0]

/-- The longest element of the Weyl group of the Levi factor, acting on weights. -/
def w0L (μ : Wt) : Wt := w0LWord.foldr refl μ

/-- The closure of a list of weights under the simple reflections of the Levi factor
(`n` rounds). -/
def leviOrbitAux : ℕ → List Wt → List Wt
  | 0, S => S
  | n + 1, S =>
    leviOrbitAux n (S ++ S.flatMap fun μ => [0, 2, 3, 4, 5].map fun i => refl i μ).dedup

/-- The weights of the irreducible Levi representation with minuscule highest weight `μ`
(its orbit under the Weyl group of the Levi factor). -/
def leviOrbit (μ : Wt) : List Wt := leviOrbitAux 16 [μ]

/-- The irreducible summands of `𝒮^λ ⊗ 𝒮^μ` for a minuscule Levi weight `μ` (every
fundamental weight of `A₅` is minuscule): the weights `λ + w`, `w` a weight of `V_L(μ)`, that
are Levi-dominant, each once. -/
def tensorMinuscule (lam μ : Wt) : List Wt :=
  ((leviOrbit μ).map fun w => lam + w).filter LDom

end E6Adjoint.Combinatorics
