-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Combinatorics.Defs.BBW

@[expose] public section

/-!
# The collections of Theorem 1.1, as lists of named bundles

An object is a kind and a twist: `(k, t)` stands for `k(t) = k ⊗ 𝒪_X(t)`, where the kind `k` is
`𝒪_X`, `T̃_X` (the rank-`22` extension of the tangent bundle), `𝒮^{aω₁}` or `𝒮^{aω₆}`.

* `B0`: the starting block `(𝒪, T̃, 𝒮^{ω₁}, 𝒮^{ω₆}, 𝒮^{2ω₁}, 𝒮^{2ω₆})`; `N66`: the rectangular
  collection `B0(0), …, B0(10)`; `extras`: the six rank-`56` bundles.
* `C1`: the `72`-object ordering of Theorem 1.1(2), as printed.
* `Aprime0`, `Bprime0`, `Lmin`: the blocks of the Lefschetz decomposition of Theorem 1.1(3)
  (`A'₀` in twists `0, 1, 2`, then `B'₀` in twists `3, …, 10`), and `LminSpec` its object set
  as described in Theorem 1.1(3).
* `extSummands X Y`: for irreducible kinds, the irreducible summands `ν` of `X^∨ ⊗ Y` with
  `Ext^•(X, Y) = H^•(X, ⊕ 𝒮^ν)`, by the decompositions printed in the proof of Lemma 3.1 (and their
  `σ`-images); `none` when `T̃_X` is involved (not irreducible).
-/

namespace E6Adjoint.Combinatorics

/-- The kinds of bundles in the collections. `S1 a = 𝒮^{aω₁}`, `S6 a = 𝒮^{aω₆}`. -/
inductive Kind where
  | O
  | T
  | S1 (a : ℕ)
  | S6 (a : ℕ)
  deriving DecidableEq

/-- An object `k(t)`. -/
abbrev Obj := Kind × ℤ

/-- The outer involution on kinds (`σ^*` fixes `𝒪` and `T̃`, swaps `𝒮^{aω₁} ↔ 𝒮^{aω₆}`). -/
def Kind.sigma : Kind → Kind
  | .O => .O
  | .T => .T
  | .S1 a => .S6 a
  | .S6 a => .S1 a

/-- The starting block `𝓑₀`. -/
def B0 : List Kind := [.O, .T, .S1 1, .S6 1, .S1 2, .S6 2]

/-- The rectangular Lefschetz collection `𝓝 = ⟨𝓑₀(0), …, 𝓑₀(10)⟩` (`66` objects). -/
def N66 : List Obj := (List.range 11).flatMap fun t => B0.map fun k => (k, (t : ℤ))

/-- The six rank-`56` bundles `𝒮^{3ω₁}(0,1,2)` and `𝒮^{3ω₆}(1,2,3)`. -/
def extras : List Obj :=
  [(.S1 3, 0), (.S1 3, 1), (.S1 3, 2), (.S6 3, 1), (.S6 3, 2), (.S6 3, 3)]

/-- The ordering `𝓒₁` of Theorem 1.1(2), as printed. -/
def C1 : List Obj :=
  [(.O, 0), (.T, 0), (.S1 1, 0), (.S6 1, 0), (.S6 2, 0), (.S1 2, 0),
   (.O, 1), (.T, 1), (.S6 1, 1), (.S6 2, 1), (.S6 3, 1), (.S1 1, 1),
   (.O, 2), (.T, 2), (.S6 1, 2), (.S6 2, 2), (.S6 3, 2), (.S1 3, 0), (.S1 2, 1), (.S1 1, 2),
   (.O, 3), (.T, 3), (.S6 1, 3), (.S6 2, 3), (.S6 3, 3), (.S1 3, 1), (.S1 2, 2), (.S1 3, 2),
     (.S1 1, 3), (.S1 2, 3)] ++
  (List.range 7).flatMap fun s => B0.map fun k => (k, ((s + 4 : ℕ) : ℤ))

/-- The starting block `𝓐'₀` of Theorem 1.1(3). -/
def Aprime0 : List Obj :=
  [(.O, 0), (.T, 0), (.S6 1, 0), (.S6 2, 0), (.S6 3, 0), (.S1 3, -2), (.S1 2, -1), (.S1 1, 0)]

/-- The `6`-object subblock `𝓑'₀` of Theorem 1.1(3). -/
def Bprime0 : List Obj := [(.O, 0), (.T, 0), (.S6 1, 0), (.S6 2, 0), (.S1 2, -1), (.S1 1, 0)]

/-- Twist every object of a block by `𝒪_X(s)`. -/
def twistBlock (s : ℤ) (B : List Obj) : List Obj := B.map fun x => (x.1, x.2 + s)

/-- The blocks of `𝓛_min`: `𝓐'₀(0), 𝓐'₀(1), 𝓐'₀(2), 𝓑'₀(3), …, 𝓑'₀(10)`. -/
def Lmin : List (List Obj) :=
  [twistBlock 0 Aprime0, twistBlock 1 Aprime0, twistBlock 2 Aprime0] ++
    (List.range 8).map fun s => twistBlock ((s + 3 : ℕ) : ℤ) Bprime0

/-- The objects of `𝓛_min` as described in Theorem 1.1(3): `𝒪, T̃, 𝒮^{ω₆}, 𝒮^{2ω₆}, 𝒮^{ω₁}` in
twists `0, …, 10`, `𝒮^{2ω₁}` in twists `-1, …, 9`, `𝒮^{3ω₁}` in twists `-2, -1, 0`, and `𝒮^{3ω₆}` in
twists `0, 1, 2`. -/
def LminSpec : List Obj :=
  ((List.range 11).flatMap fun t =>
      [Kind.O, .T, .S6 1, .S6 2, .S1 1].map fun k => (k, (t : ℤ))) ++
    ((List.range 11).map fun t => (Kind.S1 2, (t : ℤ) - 1)) ++
    ((List.range 3).map fun t => (Kind.S1 3, (t : ℤ) - 2)) ++
    ((List.range 3).map fun t => (Kind.S6 3, (t : ℤ)))

/-- The irreducible summands `ν` with `Ext^•(k₁(t₁), k₂(t₂)) = H^•(X, ⊕ 𝒮^ν)` for irreducible kinds,
by the decompositions printed in the proof of Lemma 3.1 (and their `σ`-images); `none` if a kind is
`T̃_X`. -/
def extSummands : Obj → Obj → Option (List Wt)
  | (.O, t₁), (.O, t₂) => some [mk 0 (t₂ - t₁) 0 0 0 0]
  | (.O, t₁), (.S1 b, t₂) => some [mk b (t₂ - t₁) 0 0 0 0]
  | (.O, t₁), (.S6 b, t₂) => some [mk 0 (t₂ - t₁) 0 0 0 b]
  | (.S1 a, t₁), (.O, t₂) => some [mk 0 (-(a : ℤ) - (t₁ - t₂)) 0 0 0 a]
  | (.S6 a, t₁), (.O, t₂) => some [mk a (-(a : ℤ) - (t₁ - t₂)) 0 0 0 0]
  | (.S1 a, t₁), (.S1 b, t₂) => some (homSame a b (t₁ - t₂))
  | (.S6 a, t₁), (.S6 b, t₂) => some ((homSame a b (t₁ - t₂)).map sigma)
  | (.S1 a, t₁), (.S6 b, t₂) => some (homOpp a b (t₁ - t₂))
  | (.S6 a, t₁), (.S1 b, t₂) => some ((homOpp a b (t₁ - t₂)).map sigma)
  | _, _ => none

/-- `Ext^•(X, Y)` between irreducible objects, by the Borel–Weil–Bott computation. -/
def extIrr (X Y : Obj) : Option (List (ℕ × Wt)) := (extSummands X Y).bind extProfile

/-- Every backward pair of irreducible objects of the list `L` has vanishing `Ext^•`: for
positions `i < j` with both objects irreducible, `Ext^•(L[j], L[i]) = 0`. -/
def irreducibleBackwardVanish (L : List Obj) : Prop :=
  ∀ i j : Fin L.length, i < j →
    (extSummands L[j] L[i]).all (fun S => decide (extProfile S = some [])) = true

instance : DecidablePred irreducibleBackwardVanish := fun L => by
  unfold irreducibleBackwardVanish; infer_instance

end E6Adjoint.Combinatorics
