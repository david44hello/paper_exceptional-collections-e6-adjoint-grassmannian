-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Combinatorics.Defs.Collection
public import E6Adjoint.Combinatorics.Defs.Koszul
public import E6Adjoint.Combinatorics.Defs.Certificate

@[expose] public section

/-!
# Graded `Ext` computations with `T̃_X`, and the rule checks of Appendix A

**Graded computations with `T̃_X`.** `T̃_X` is not irreducible; its graded pieces are
`grT = 𝒪 ⊕ 𝒮^{ω₄}(-1) ⊕ 𝒪(1)`. For an irreducible `𝒮^v`, with `d` = source twist − target twist:

* `toGrT v d`: the summands of `(𝒮^v)^∨(-d) ⊗ gr(T̃_X)`, for `Ext^•(𝒮^v(d), gr T̃_X)`;
* `fromGrT v d`: the summands of `gr(T̃_X)^∨(-d) ⊗ 𝒮^v`, for `Ext^•(gr T̃_X(d), 𝒮^v)`;
* `grTgrT d`: the summands of `gr(T̃_X)^∨(-d) ⊗ gr(T̃_X)`, for `Ext^•(gr T̃_X(d), gr T̃_X)`.

Each tensor product has a minuscule second factor and is decomposed by `tensorMinuscule`. If the
graded `Ext` vanishes, so does the `Ext` of the filtered bundle by the exact triangle arguments in `TriangulatedCalculus`.

**Rule checks of Appendix A.** `earlier i` are the weights of the first `i` rows. `checkRow i r`
checks the deduction rule of row `r` at position `i` (counted from `0`) where it can be decided with
the minuscule rule, and is `none` for the other rules:

* `seed`: the weight is that of an irreducible object of `𝓒₁`;
* `tTilde t`: the weight is `ω₄ + (t-1)ω₂`, `T̃_X(t)` is in `𝓒₁`, and `𝒪(t)`, `𝒪(t+1)` are earlier
  (`gr T̃_X(t) = 𝒪(t) ⊕ 𝒮^{ω₄}(t-1) ⊕ 𝒪(t+1)`);
* `m2 t`: the weight is `ω₁ + ω₆ + (t-1)ω₂`, `T̃_X(t-1)` and `T̃_X(t)` are in `𝓒₁`, and `𝒪(t)` is
  earlier (the monad `M₂(t)`);
* `filt n μ` with `n ∈ {1, 6}`: `μ` is earlier, the row's weight occurs exactly once among the
  pieces of `gr(V(ω_n)) ⊗ 𝒮^μ`, and every other piece is earlier (rule (R3));
* `filt 2 μ`: the same with the pieces of `gr(V(ω₂)) ⊗ 𝒮^μ` (`grV2Pieces`);
* `monad n μ` with `n ∈ {1, 6}`: `μ` and every summand of `𝒮^{ω₁}(-1) ⊗ 𝒮^μ` and `𝒮^{ω₁} ⊗ 𝒮^μ`
  (for `n = 6`: `𝒮^{ω₆}(-1)`, `𝒮^{ω₆}`) are earlier, and the row's weight is a summand of the
  monad's cohomology `𝒮^{ω₅}(-1) ⊗ 𝒮^μ` (for `n = 6`: `𝒮^{ω₃}(-1) ⊗ 𝒮^μ`) (rule (R1), `k = 1`);
* `monadL 2 n μ` with `n ∈ {1, 6}`: every term `𝒮^{pω₁}(-p) ⊗ 𝒮^{rω₁} ⊗ 𝒮^μ` (`p + r ≤ 2`) of
  `Λ²(M₁) ⊗ 𝒮^μ` is earlier and the row's weight is a summand of `Λ²(𝒮^{ω₅}(-1)) ⊗ 𝒮^μ` (for `n = 6`,
  the `σ`-mirror) (rule (R1), `k = 2`). Symmetric squares and `𝒮^{ω₄+ω₆}` are obtained as multiset
  differences of minuscule tensor products (`sym2W1`, `lam2M1Coh`).
-/

namespace E6Adjoint.Combinatorics

/-- The summands of `(𝒮^v)^∨(-d) ⊗ gr(T̃_X)`. -/
def toGrT (v : Wt) (d : ℤ) : List Wt :=
  grT.flatMap fun g => tensorMinuscule (twist (-d) (dualL v)) g

/-- The summands of `gr(T̃_X)^∨(-d) ⊗ 𝒮^v`. -/
def fromGrT (v : Wt) (d : ℤ) : List Wt :=
  grT.flatMap fun g => tensorMinuscule (twist (-d) v) (dualL g)

/-- The summands of `gr(T̃_X)^∨(-d) ⊗ gr(T̃_X)`. -/
def grTgrT (d : ℤ) : List Wt :=
  grT.flatMap fun g => grT.flatMap fun h => tensorMinuscule (twist (-d) (dualL g)) h

/-- The weight of an irreducible object `k(t)`; `none` for `T̃_X(t)`. -/
def objWt : Obj → Option Wt
  | (.O, t) => some (mk 0 t 0 0 0 0)
  | (.S1 a, t) => some (mk a t 0 0 0 0)
  | (.S6 a, t) => some (mk 0 t 0 0 0 a)
  | (.T, _) => none

/-- The weights of the irreducible objects of `𝓒₁`. -/
def C1IrrWts : List Wt := C1.filterMap objWt

/-- The graded pieces of `V(ω₁) ⊗ 𝒪_X` and `V(ω₆) ⊗ 𝒪_X` (Proposition 2.1). -/
def grV (n : ℕ) : List Wt :=
  if n = 1 then [mk 1 (-1) 0 0 0 0, mk 0 (-1) 0 0 1 0, mk 1 0 0 0 0 0]
  else [mk 0 (-1) 0 0 0 1, mk 0 (-1) 1 0 0 0, mk 0 0 0 0 0 1]

/-- The weights of the first `i` rows of the table. -/
def earlier (i : ℕ) : List Wt := (certTable.take i).map CertRow.wt

/-- The check of rule (R3) for `Filt(V(ω_n) x μ)`. -/
def filtOK (i : ℕ) (w μ : Wt) (n : ℕ) : Bool :=
  let pieces := (grV n).flatMap fun g => tensorMinuscule μ g
  decide (μ ∈ earlier i) && pieces.count w == 1 &&
    pieces.all fun p => decide (p = w) || decide (p ∈ earlier i)

/-- The check of rule (R1), `k = 1`, for `Monad(M_n x μ)`. -/
def monadOK (i : ℕ) (w μ : Wt) (n : ℕ) : Bool :=
  let (sub, quot, coh) := if n = 1 then (mk 1 (-1) 0 0 0 0, mk 1 0 0 0 0 0, mk 0 (-1) 0 0 1 0)
    else (mk 0 (-1) 0 0 0 1, mk 0 0 0 0 0 1, mk 0 (-1) 1 0 0 0)
  decide (μ ∈ earlier i) &&
    (tensorMinuscule μ sub ++ tensorMinuscule μ quot).all (fun p => decide (p ∈ earlier i)) &&
    decide (w ∈ tensorMinuscule μ coh)

/-- Iterated tensor product `𝒮^μ ⊗ 𝒮^{g₁} ⊗ ⋯ ⊗ 𝒮^{gₙ}` with minuscule `gⱼ`, all summands with
multiplicity. -/
def tensorList (μ : Wt) (gs : List Wt) : List Wt :=
  gs.foldl (fun acc g => acc.flatMap fun p => tensorMinuscule p g) [μ]

/-- The pieces of `gr(V(ω₂)) ⊗ 𝒮^μ` (Proposition 2.1), with multiplicity: `𝒪(-1)`, `𝒮^{ω₄}(-2)`,
`𝒮^{ω₁+ω₆}(-1) ⊕ 𝒪 = 𝒮^{ω₁} ⊗ 𝒮^{ω₆}(-1)` (Section 2.1), `𝒮^{ω₄}(-1)`, `𝒪(1)`, each tensored with
`𝒮^μ`. -/
def grV2Pieces (μ : Wt) : List Wt :=
  [twist (-1) μ] ++ tensorMinuscule μ (mk 0 (-2) 0 1 0 0) ++
    tensorList μ [mk 1 0 0 0 0 0, mk 0 (-1) 0 0 0 1] ++ tensorMinuscule μ (mk 0 (-1) 0 1 0 0) ++
    [twist 1 μ]

/-- The check of rule (R3) for `Filt(V(ω₂) x μ)`. -/
def filt2OK (i : ℕ) (w μ : Wt) : Bool :=
  let pieces := grV2Pieces μ
  decide (μ ∈ earlier i) && pieces.count w == 1 &&
    pieces.all fun p => decide (p = w) || decide (p ∈ earlier i)

/-- The summands of `Sym²(𝒮^{ω₁}(t)) ⊗ 𝒮^μ`, with multiplicity:
`𝒮^{ω₁}(t) ⊗ 𝒮^{ω₁}(t) ⊗ 𝒮^μ` minus `Λ²(𝒮^{ω₁}(t)) ⊗ 𝒮^μ = 𝒮^{ω₃}(2t) ⊗ 𝒮^μ` (as multisets). -/
def sym2W1 (t : ℤ) (μ : Wt) : List Wt :=
  (tensorList μ [mk 1 t 0 0 0 0, mk 1 t 0 0 0 0]).diff (tensorMinuscule μ (mk 0 (2 * t) 1 0 0 0))

/-- The terms `𝒮^{pω₁}(-p) ⊗ 𝒮^{rω₁} ⊗ 𝒮^μ`, `p + r ≤ 2`, of `Λ²(M₁) ⊗ 𝒮^μ` (Proposition 2.2). -/
def lam2M1Terms (μ : Wt) : List Wt :=
  [μ] ++ tensorMinuscule μ (mk 1 (-1) 0 0 0 0) ++ tensorMinuscule μ (mk 1 0 0 0 0 0) ++
    sym2W1 (-1) μ ++ tensorList μ [mk 1 (-1) 0 0 0 0, mk 1 0 0 0 0 0] ++ sym2W1 0 μ

/-- The summands of `Λ²(𝒮^{ω₅}(-1)) ⊗ 𝒮^μ = 𝒮^{ω₄+ω₆}(-2) ⊗ 𝒮^μ`, with multiplicity:
`𝒮^{ω₄}(-1) ⊗ 𝒮^{ω₆}(-1) ⊗ 𝒮^μ` minus `𝒮^{ω₃}(-1) ⊗ 𝒮^μ` (as multisets). -/
def lam2M1Coh (μ : Wt) : List Wt :=
  (tensorList μ [mk 0 (-1) 0 1 0 0, mk 0 (-1) 0 0 0 1]).diff (tensorMinuscule μ (mk 0 (-1) 1 0 0 0))

/-- The check of rule (R1), `k = 2`, for `Monad(L2(M_n) x μ)`: every term is earlier and the row's weight
is a summand of the cohomology (for `n = 6`, the `σ`-mirror: conjugate everything by `σ`). -/
def monadL2OK (i : ℕ) (w μ : Wt) (n : ℕ) : Bool :=
  if n = 1 then
    (lam2M1Terms μ).all (fun p => decide (p ∈ earlier i)) && decide (w ∈ lam2M1Coh μ)
  else
    ((lam2M1Terms (sigma μ)).map sigma).all (fun p => decide (p ∈ earlier i)) &&
      decide (w ∈ (lam2M1Coh (sigma μ)).map sigma)

/-- The rule check of row `r` at position `i`; `none` where the rule is not checked here. -/
def checkRow (i : ℕ) (r : CertRow) : Option Bool :=
  match r.rule with
  | .seed => some (decide (r.wt ∈ C1IrrWts))
  | .tTilde t => some (decide (r.wt = mk 0 (t - 1) 0 1 0 0) && decide ((Kind.T, t) ∈ C1) &&
      decide (mk 0 t 0 0 0 0 ∈ earlier i) && decide (mk 0 (t + 1) 0 0 0 0 ∈ earlier i))
  | .m2 t => some (decide (r.wt = mk 1 (t - 1) 0 0 0 1) && decide ((Kind.T, t - 1) ∈ C1) &&
      decide ((Kind.T, t) ∈ C1) && decide (mk 0 t 0 0 0 0 ∈ earlier i))
  | .filt n μ => if n = 1 ∨ n = 6 then some (filtOK i r.wt μ n)
      else if n = 2 then some (filt2OK i r.wt μ) else none
  | .monad n μ => if n = 1 ∨ n = 6 then some (monadOK i r.wt μ n) else none
  | .monadL k n μ => if k = 2 ∧ (n = 1 ∨ n = 6) then some (monadL2OK i r.wt μ n) else none
  | _ => none

/-- The results of the rule checks, row by row. -/
def checkResults : List (Option Bool) :=
  (List.range certTable.length).zipWith (fun i r => checkRow i r) certTable

end E6Adjoint.Combinatorics
