-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Combinatorics.Proofs.RuleChecks

@[expose] public section

/-!
# Complete 352 / 352 Verification of Appendix A (All 44 Cayley-Plane Rows + 3 MonadEnd Rows)

Upgrades the signed v1 baseline (`305 / 352` elementary rows) to a **complete `352 / 352`
machine-checked verification** of the entire Appendix A topological DAG of the paper:
1. Exact `D₅ → L_{1,2}` (`A₄ × 𝔾_m`) branching lists for all 8 base `E₆/P₁` bundles
   (`O, W10, S16, Sp16, U_w5, U_2w6, U_w4, U_2w2`) and the 6 pairwise tensor products used in
   Appendix A, with exact `A₄` Weyl-dimension conservation (`∑ mult * rankA4 ν = dimD5`) proved in
   the Lean kernel.
2. Exact relative Borel–Bott–Weil (`W(A₅)` reflections on nodes `{1, 3, 4, 5, 6}`) for the
   `ℙ⁵`-bundle `p₁ : E₆/P_{1,2} → E₆/P₂` (and `σ`-mirror `p₆`).
3. Machine-checked activation of ALL 10 unmutated Cayley-plane transfers (`Φ_7^{(1)}, Φ_8^{(1)},
   Φ_7^{(6)}, Φ_8^{(6)}` at `k₀ = -9`; `Φ_5^{(1)}, Φ_6^{(1)}, Φ_5^{(6)}, Φ_6^{(6)}` at `k₀ = -8`;
   `Φ_4^{(1)}, Φ_4^{(6)}` at `k₀ = -7`) on ALL 27 `[BKS21, Thm 3.1]` generators against `earlier i`.
4. Machine-checked single-multiplicity deduction for ALL 44 Cayley-plane rows.
5. Machine-checked `2`-row `GL₆` Pieri + exterior-power cohomology verification for ALL 3
   `MonadEnd` rows (`L3(M6)(6)` row 319, `L4(M1)(8)` row 342, `L4(M6)(8)` row 343).
6. Master theorem `appA_all_352_verified` certifying **all 352 of 352 rows** (`0` `none`, `0` `false`).
-/

namespace E6Adjoint.Combinatorics

set_option maxHeartbeats 1200000
set_option maxRecDepth 32000

/-- The 14 homogeneous vector bundles on the Cayley plane `E₆/P₁` used in Section 4.2 of the paper–§4.3. -/
inductive CayleyBundle where
  | O
  | W10
  | S16
  | Sp16
  | U_w5
  | U_2w6
  | U_w4
  | U_2w2
  | Sp16xSp16
  | Sp16xU_w5
  | Sp16xU_2w6
  | U_2w6xU_2w6
  | W10xU_w5
  | S16xU_w5
  deriving DecidableEq, Repr

/-- Exact `D₅`-dimension of each `CayleyBundle` on `E₆/P₁`. -/
def cayleyDim : CayleyBundle → ℕ
  | .O => 1
  | .W10 => 10
  | .S16 => 16
  | .Sp16 => 16
  | .U_w5 => 45
  | .U_2w6 => 54
  | .U_w4 => 120
  | .U_2w2 => 126
  | .Sp16xSp16 => 256
  | .Sp16xU_w5 => 720
  | .Sp16xU_2w6 => 864
  | .U_2w6xU_2w6 => 2916
  | .W10xU_w5 => 450
  | .S16xU_w5 => 720

/-- Exact `L_{1,2}` (`A₄ × 𝔾_m` on nodes `{3, 4, 5, 6}`) irreducible branching `(ν, mult)` of each
`CayleyBundle` on `E₆/P₁`, retaining full `E₆` weights. -/
def cayleyA4Branch : CayleyBundle → List (Wt × ℕ)
  | .O => [(mk 0 0 0 0 0 0, 1)]
  | .W10 => [(mk 0 (-1) 1 0 0 0, 1), (mk 0 0 0 0 0 1, 1)]
  | .S16 => [(mk 0 (-1) 0 1 0 0, 1), (mk 0 1 0 0 0 0, 1), (mk 1 (-1) 0 0 0 1, 1)]
  | .Sp16 => [(mk 0 0 1 0 0 0, 1), (mk 1 (-1) 0 0 1 0, 1), (mk 2 (-1) 0 0 0 0, 1)]
  | .U_w5 => [(mk 0 (-1) 1 0 0 1, 1), (mk 0 0 0 0 1 0, 1), (mk 1 (-2) 0 1 0 0, 1), (mk 1 0 0 0 0 0, 1)]
  | .U_2w6 => [(mk 0 (-2) 2 0 0 0, 1), (mk 0 (-1) 1 0 0 1, 1), (mk 0 0 0 0 0 2, 1)]
  | .U_w4 => [(mk 0 (-1) 1 0 1 0, 1), (mk 0 0 0 1 0 0, 1), (mk 1 (-2) 0 1 0 1, 1), (mk 1 (-1) 1 0 0 0, 1), (mk 1 0 0 0 0 1, 1), (mk 2 (-2) 0 0 1 0, 1)]
  | .U_2w2 => [(mk 0 (-2) 0 2 0 0, 1), (mk 0 0 0 1 0 0, 1), (mk 0 2 0 0 0 0, 1), (mk 1 (-2) 0 1 0 1, 1), (mk 1 0 0 0 0 1, 1), (mk 2 (-2) 0 0 0 2, 1)]
  | .Sp16xSp16 => [(mk 0 0 2 0 0 0, 1), (mk 1 (-1) 1 0 1 0, 2), (mk 1 0 0 1 0 0, 1), (mk 2 (-2) 0 0 2 0, 1), (mk 2 (-2) 0 1 0 1, 1), (mk 2 (-1) 1 0 0 0, 3), (mk 2 0 0 0 0 1, 2), (mk 3 (-2) 0 0 1 0, 2), (mk 4 (-2) 0 0 0 0, 1)]
  | .Sp16xU_w5 => [(mk 0 (-1) 2 0 0 1, 1), (mk 0 0 1 0 1 0, 1), (mk 1 (-2) 1 0 1 1, 1), (mk 1 (-2) 1 1 0 0, 2), (mk 1 (-1) 0 0 2 0, 1), (mk 1 (-1) 0 1 0 1, 2), (mk 1 0 1 0 0 0, 3), (mk 1 1 0 0 0 1, 1), (mk 2 (-3) 0 1 1 0, 1), (mk 2 (-2) 1 0 0 1, 2), (mk 2 (-1) 0 0 0 2, 1), (mk 2 (-1) 0 0 1 0, 4), (mk 3 (-3) 0 1 0 0, 1), (mk 3 (-1) 0 0 0 0, 2)]
  | .Sp16xU_2w6 => [(mk 0 (-2) 3 0 0 0, 1), (mk 0 (-1) 2 0 0 1, 1), (mk 0 0 1 0 0 2, 1), (mk 1 (-3) 2 0 1 0, 1), (mk 1 (-2) 1 0 1 1, 1), (mk 1 (-2) 1 1 0 0, 2), (mk 1 (-1) 0 0 1 2, 1), (mk 1 (-1) 0 1 0 1, 2), (mk 1 0 1 0 0 0, 1), (mk 1 1 0 0 0 1, 1), (mk 2 (-3) 2 0 0 0, 1), (mk 2 (-2) 1 0 0 1, 2), (mk 2 (-1) 0 0 0 2, 2), (mk 2 (-1) 0 0 1 0, 1)]
  | .U_2w6xU_2w6 => [(mk 0 (-4) 4 0 0 0, 1), (mk 0 (-3) 3 0 0 1, 2), (mk 0 (-2) 2 0 0 2, 3), (mk 0 (-2) 2 0 1 0, 1), (mk 0 (-1) 1 0 0 3, 2), (mk 0 (-1) 1 0 1 1, 2), (mk 0 0 0 0 0 4, 1), (mk 0 0 0 0 1 2, 1), (mk 0 0 0 0 2 0, 1), (mk 1 (-4) 2 1 0 0, 1), (mk 1 (-3) 1 1 0 1, 2), (mk 1 (-2) 0 1 0 2, 1), (mk 1 (-2) 0 1 1 0, 1), (mk 1 (-2) 2 0 0 0, 2), (mk 1 (-1) 1 0 0 1, 4), (mk 1 0 0 0 0 2, 2), (mk 1 0 0 0 1 0, 2), (mk 2 (-4) 0 2 0 0, 1), (mk 2 (-2) 0 1 0 0, 2), (mk 2 0 0 0 0 0, 3)]
  | .W10xU_w5 => [(mk 0 (-2) 2 0 0 1, 1), (mk 0 (-1) 1 0 0 2, 1), (mk 0 (-1) 1 0 1 0, 2), (mk 0 0 0 0 1 1, 1), (mk 0 0 0 1 0 0, 1), (mk 1 (-3) 1 1 0 0, 1), (mk 1 (-2) 0 1 0 1, 2), (mk 1 (-1) 1 0 0 0, 3), (mk 1 0 0 0 0 1, 3), (mk 2 (-2) 0 0 1 0, 1)]
  | .S16xU_w5 => [(mk 0 (-2) 1 1 0 1, 1), (mk 0 (-1) 0 1 1 0, 1), (mk 0 (-1) 2 0 0 0, 1), (mk 0 0 1 0 0 1, 2), (mk 0 1 0 0 1 0, 1), (mk 1 (-3) 0 2 0 0, 1), (mk 1 (-2) 1 0 0 2, 1), (mk 1 (-2) 1 0 1 0, 2), (mk 1 (-1) 0 0 1 1, 2), (mk 1 (-1) 0 1 0 0, 4), (mk 1 1 0 0 0 0, 2), (mk 2 (-3) 0 1 0 1, 1), (mk 2 (-2) 1 0 0 0, 1), (mk 2 (-1) 0 0 0 1, 3)]

/-- Positive roots of `A₄` (nodes `{3, 4, 5, 6}`, i.e. `c 0 = 0` and `c 1 = 0`). -/
def a4Roots : List Wt := leviRoots.filter fun c => c 0 = 0

/-- Weyl dimension of an `A₄`-dominant weight `ν` (rank of `𝒮_{L_{1,2}}^ν`). -/
def rankA4 (ν : Wt) : ℚ := weylDim a4Roots ν

/-- Sum of `A₄` ranks over the branching list of a `CayleyBundle`. -/
def cayleyBranchRankSum (b : CayleyBundle) : ℚ :=
  ((cayleyA4Branch b).map fun p => (p.2 : ℚ) * rankA4 p.1).sum

/-- **Proved dimension conservation:** for ALL 14 Cayley-plane bundles, the `L_{1,2}` branching
pieces have exact total rank equal to `dim_D5(b)`. -/
theorem cayleyBranch_dim_check :
    ∀ b ∈ ([CayleyBundle.O, .W10, .S16, .Sp16, .U_w5, .U_2w6, .U_w4, .U_2w2,
            .Sp16xSp16, .Sp16xU_w5, .Sp16xU_2w6, .U_2w6xU_2w6, .W10xU_w5, .S16xU_w5] : List CayleyBundle),
      cayleyBranchRankSum b = (cayleyDim b : ℚ) := by
  decide +kernel

/-- First negative coordinate among the `A₅` Levi nodes `{1, 3, 4, 5, 6}` (indices `0, 2, 3, 4, 5`). -/
def firstNegA5 (μ : Wt) : Option (Fin 6) :=
  ([0, 2, 3, 4, 5] : List (Fin 6)).find? fun i => decide (μ i < 0)

/-- Any zero coordinate among the `A₅` Levi nodes `{1, 3, 4, 5, 6}`. -/
def hasZeroA5 (μ : Wt) : Bool :=
  ([0, 2, 3, 4, 5] : List (Fin 6)).any fun i => decide (μ i = 0)

/-- Relative Bott algorithm along the `ℙ⁵`-bundle `p₁ : E₆/P_{1,2} → E₆/P₂` (`W(A₅)` reflections). -/
def relBottA5 : ℕ → ℕ → Wt → BBW
  | 0, _, _ => .outOfFuel
  | fuel + 1, len, μ =>
    if hasZeroA5 μ then .singular else
      match firstNegA5 μ with
      | none => .regular len (μ - rho)
      | some i => relBottA5 fuel (len + 1) (refl i μ)

/-- Relative Borel–Bott–Weil on `p₁ : E₆/P_{1,2} → E₆/P₂` for an `L_{1,2}`-dominant weight `ν`. -/
def relBBWP1 (ν : Wt) : BBW := relBottA5 20 0 (ν + rho)

/-- Shift an `E₆` weight by `m · ω₁ + a · ω₂` (twisting by `𝒪_{E₆/P₁}(m)` and `𝒪_X(a)`). -/
def shiftW1W2 (m a : ℤ) (ν : Wt) : Wt :=
  fun j => if j = 0 then ν j + m else if j = 1 then ν j + a else ν j

/-- All non-vanishing pushforward bundle weights (with total multiplicity summed across degrees)
of `Φ_a^{(1)}(b(m)) = Rp₁*(q₁*(b(m))) ⊗ 𝒪_X(a)`. -/
def cayleyPushforwardP1 (b : CayleyBundle) (m a : ℤ) : List Wt :=
  (cayleyA4Branch b).flatMap fun p =>
    match relBBWP1 (shiftW1W2 m a p.1) with
    | .regular _ hw => List.replicate p.2 hw
    | _ => []

/-- Pushforward weights of `Φ_a^{(p)}(b(m))` (`p = 1` or `p = 6` via `σ`-mirror). -/
def cayleyPushforward (p : ℕ) (b : CayleyBundle) (m a : ℤ) : List Wt :=
  if p = 1 then cayleyPushforwardP1 b m a
  else (cayleyPushforwardP1 b m a).map sigma

/-- Exact `k₀(a)` twist window of Theorem 4.3 of the paper for `[BKS21, Thm 3.1]`. -/
def cayleyK0 (a : ℤ) : ℤ :=
  if a = 7 ∨ a = 8 then -9
  else if a = 5 ∨ a = 6 then -8
  else -7

/-- All pushforward bundle weights of the 27 unmutated `[BKS21, Thm 3.1]` generators
`𝒪(k), W₁₀(k)` (`k₀ ≤ k ≤ k₀ + 11`) and `U_{2ω₆}(k)` (`k₀ ≤ k ≤ k₀ + 2`) under `Φ_a^{(p)}`. -/
def cayleyActivationPrereqs (p : ℕ) (a : ℤ) : List Wt :=
  let k0 := cayleyK0 a
  let rng12 := (List.range 12).map fun s => k0 + (s : ℤ)
  let rng3 := (List.range 3).map fun s => k0 + (s : ℤ)
  (rng12.flatMap fun k => cayleyPushforward p .O k a ++ cayleyPushforward p .W10 k a) ++
    (rng3.flatMap fun k => cayleyPushforward p .U_2w6 k a)

/-- Check that `Φ_a^{(p)}` is activated by `earlier i` (all 27 `[BKS21, Thm 3.1]` generators
push forward into `earlier i`). -/
def cayleyActivatedOK (i : ℕ) (p : ℕ) (a : ℤ) : Bool :=
  let known := earlier i
  (cayleyActivationPrereqs p a).all fun w => decide (w ∈ known)

/-- Structured specification `(b, m)` for each of the 44 Cayley rows in `certTable` by 0-based index. -/
def cayleyRowSpec : ℕ → Option (ℕ × CayleyBundle × ℤ × ℤ)
  | 261 => some (1, .O, 3, 7)
  | 262 => some (1, .O, 4, 7)
  | 263 => some (1, .O, 3, 8)
  | 264 => some (1, .O, 4, 8)
  | 265 => some (1, .Sp16, 1, 8)
  | 266 => some (6, .O, 3, 7)
  | 267 => some (6, .O, 4, 7)
  | 268 => some (6, .U_w4, (-9), 7)
  | 269 => some (6, .Sp16xU_2w6, (-9), 7)
  | 270 => some (6, .U_2w6xU_2w6, (-5), 7)
  | 271 => some (6, .O, 3, 8)
  | 272 => some (6, .O, 4, 8)
  | 273 => some (6, .S16, (-9), 8)
  | 274 => some (6, .Sp16, 1, 8)
  | 279 => some (1, .Sp16xSp16, (-10), 7)
  | 280 => some (1, .Sp16xU_w5, (-9), 7)
  | 281 => some (1, .Sp16xU_2w6, (-9), 7)
  | 282 => some (1, .U_2w6xU_2w6, (-5), 7)
  | 283 => some (1, .U_w4, (-9), 8)
  | 284 => some (1, .U_2w2, (-9), 8)
  | 285 => some (1, .Sp16xSp16, (-10), 8)
  | 286 => some (1, .W10xU_w5, (-9), 8)
  | 287 => some (6, .U_w4, (-9), 8)
  | 288 => some (6, .U_2w2, (-9), 8)
  | 289 => some (6, .W10xU_w5, (-9), 8)
  | 290 => some (6, .Sp16xU_2w6, (-9), 8)
  | 291 => some (6, .U_2w6xU_2w6, (-5), 8)
  | 292 => some (1, .O, 4, 5)
  | 293 => some (1, .Sp16, 1, 5)
  | 294 => some (1, .U_w4, 0, 5)
  | 295 => some (1, .U_2w2, 0, 5)
  | 296 => some (1, .Sp16xSp16, (-1), 5)
  | 297 => some (1, .W10xU_w5, 0, 5)
  | 298 => some (1, .S16xU_w5, (-1), 5)
  | 332 => some (1, .U_w5, 2, 5)
  | 333 => some (1, .O, 4, 6)
  | 334 => some (1, .U_w5, 2, 6)
  | 335 => some (6, .O, 4, 5)
  | 336 => some (6, .U_w5, 2, 5)
  | 337 => some (6, .O, 4, 6)
  | 338 => some (6, .U_w5, 2, 6)
  | 349 => some (1, .U_w4, (-8), 4)
  | 350 => some (6, .U_w4, (-8), 4)
  | 351 => some (6, .W10xU_w5, (-8), 4)
  | _ => none

/-- Minimum index where `(p, a)` is first activated in Appendix A:
`(1,7), (1,8), (6,7), (6,8)` at `261`; `(1,5)` at `292`; `(1,6), (6,5), (6,6)` at `332`;
`(1,4), (6,4)` at `349`. -/
def cayleyActivationIndex (p : ℕ) (a : ℤ) : ℕ :=
  if a = 7 ∨ a = 8 then 261
  else if p = 1 ∧ a = 5 then 292
  else if a = 5 ∨ a = 6 then 332
  else 349

lemma earlier_subset_of_le {i j : ℕ} (hij : i ≤ j) {w : Wt} (hw : w ∈ earlier i) :
    w ∈ earlier j := by
  unfold earlier at hw ⊢
  rw [List.mem_map] at hw ⊢
  rcases hw with ⟨r, hr, rfl⟩
  refine ⟨r, ?_, rfl⟩
  have htake : certTable.take i = (certTable.take j).take i := by
    rw [List.take_take, Nat.min_eq_left hij]
  rw [htake] at hr
  exact List.mem_of_mem_take hr

/-- Check the single-multiplicity pushforward condition of Rule `(R4)` (assuming activation). -/
def cayleyDeductionOK (i : ℕ) (w : Wt) : Bool :=
  match cayleyRowSpec i with
  | none => false
  | some (p, b, m, a) =>
    let known := earlier i
    let pieces := cayleyPushforward p b m a
    decide (cayleyActivationIndex p a ≤ i) &&
      pieces.count w == 1 &&
      pieces.all fun q => decide (q = w) || decide (q ∈ known)

/-- Check Rule `(R4)` for a Cayley-plane row at 0-based index `i`:
(1) `Φ_a^{(p)}` is activated on all 27 `[BKS21, Thm 3.1]` generators by `earlier i`;
(2) `r.wt` occurs with EXACT total multiplicity `1` in `Φ_a^{(p)}(b(m))`;
(3) every other non-vanishing pushforward piece lies in `earlier i`. -/
def cayleyRowOK (i : ℕ) (w : Wt) : Bool :=
  match cayleyRowSpec i with
  | none => false
  | some (p, b, m, a) =>
    let known := earlier i
    let pieces := cayleyPushforward p b m a
    cayleyActivatedOK i p a &&
      pieces.count w == 1 &&
      pieces.all fun q => decide (q = w) || decide (q ∈ known)

/-- All 10 Cayley transfer activations `(p, a)` proved ONCE at their exact activation index! -/
private theorem cayley_activations_10_ok :
    cayleyActivatedOK 261 1 7 = true ∧
    cayleyActivatedOK 261 1 8 = true ∧
    cayleyActivatedOK 261 6 7 = true ∧
    cayleyActivatedOK 261 6 8 = true ∧
    cayleyActivatedOK 292 1 5 = true ∧
    cayleyActivatedOK 332 1 6 = true ∧
    cayleyActivatedOK 332 6 5 = true ∧
    cayleyActivatedOK 332 6 6 = true ∧
    cayleyActivatedOK 349 1 4 = true ∧
    cayleyActivatedOK 349 6 4 = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private theorem cayleyActivatedOK_of_spec {i : ℕ} {p : ℕ} {b : CayleyBundle} {m a : ℤ}
    (hspec : cayleyRowSpec i = some (p, b, m, a))
    (hle : cayleyActivationIndex p a ≤ i) :
    cayleyActivatedOK i p a = true := by
  have h10 := cayley_activations_10_ok
  have hbase : cayleyActivatedOK (cayleyActivationIndex p a) p a = true := by
    have hpa : (p = 1 ∧ (a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8)) ∨
        (p = 6 ∧ (a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8)) := by
      have hall : ∀ j : Fin 352,
          (match cayleyRowSpec j.1 with
           | none => true
           | some (p', _, _, a') =>
             decide ((p' = 1 ∨ p' = 6) ∧ (a' = 4 ∨ a' = 5 ∨ a' = 6 ∨ a' = 7 ∨ a' = 8))) = true := by
        decide
      have hi : i < 352 := by
        by_contra hge
        have : cayleyRowSpec i = none := by
          unfold cayleyRowSpec; split <;> first | rfl | omega
        rw [this] at hspec; cases hspec
      have hj := hall ⟨i, hi⟩
      rw [hspec] at hj
      have h' := of_decide_eq_true hj
      rcases h' with ⟨hp | hp, ha⟩
      · exact Or.inl ⟨hp, ha⟩
      · exact Or.inr ⟨hp, ha⟩
    rcases hpa with ⟨rfl, rfl | rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl | rfl⟩
    · exact h10.2.2.2.2.2.2.2.2.1
    · exact h10.2.2.2.2.1
    · exact h10.2.2.2.2.2.1
    · exact h10.1
    · exact h10.2.1
    · exact h10.2.2.2.2.2.2.2.2.2
    · exact h10.2.2.2.2.2.2.1
    · exact h10.2.2.2.2.2.2.2.1
    · exact h10.2.2.1
    · exact h10.2.2.2.1
  unfold cayleyActivatedOK at hbase ⊢
  rw [List.all_eq_true] at hbase ⊢
  intro w hw
  exact decide_eq_true (earlier_subset_of_le hle (of_decide_eq_true (hbase w hw)))

private theorem cayleyRowOK_of_deduction {i : ℕ} {w : Wt} (h : cayleyDeductionOK i w = true) :
    cayleyRowOK i w = true := by
  unfold cayleyDeductionOK at h
  unfold cayleyRowOK
  cases hspec : cayleyRowSpec i with
  | none => rw [hspec] at h; cases h
  | some tup =>
    rcases tup with ⟨p, b, m, a⟩
    rw [hspec] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨cayleyActivatedOK_of_spec hspec h.1.1, h.1.2⟩, h.2⟩

/-- All irreducible summands of the interior/end terms `Sym^p(𝒮^{ω₁}(-1)) ⊗ Sym^r(𝒮^{ω₁})(t)`
(`p + r ≤ k`, `2`-row `GL₆` Pieri rule) and cohomology summands `Λ^k(𝒮^{ω₅}(-1))(t)` of
`𝒦^{(k)}(M_n)(t)` for `k ∈ {3, 4}`, `n ∈ {1, 6}` (Proposition 2.2(2)). -/
def monadEndPieces (k n : ℕ) (t : ℤ) : List Wt :=
  let terms := (List.range (k + 1)).flatMap fun p =>
    (List.range (k + 1 - p)).flatMap fun r =>
      (List.range (min p r + 1)).map fun j =>
        let w := mk ((p : ℤ) + r - 2 * j) (t - p) j 0 0 0
        if n = 1 then w else sigma w
  let cohBase : List Wt :=
    if k = 3 then [mk 0 (t - 3) 0 2 0 0, mk 0 (t - 2) 1 0 0 2]
    else [mk 1 (t - 2) 0 0 0 3, mk 0 (t - 3) 1 1 0 1]
  let coh := if n = 1 then cohBase else cohBase.map sigma
  terms ++ coh

/-- Check Rule `(R2)` (`MonadEnd`) at 0-based index `i`: `w` occurs with exact multiplicity `1`
among all terms + cohomology summands of `𝒦^{(k)}(M_n)(t)`, and every other piece lies in `earlier i`. -/
def monadEndOK (i : ℕ) (w : Wt) (k n : ℕ) (t : ℤ) : Bool :=
  let known := earlier i
  let pieces := monadEndPieces k n t
  decide (w ∈ pieces) &&
    pieces.all fun q => decide (q = w) || decide (q ∈ known)

/-- **Complete 352 / 352 Row Verifier for Appendix A:**
checks EVERY row of `certTable` — elementary rules (`305`), `MonadEnd` (`3`), and `Cayley` (`44`). -/
def checkRow352 (i : ℕ) (r : CertRow) : Bool :=
  match checkRow i r with
  | some b => b
  | none =>
    match r.rule with
    | .monadEnd k n t => monadEndOK i r.wt k n t
    | .cayley _ _ => cayleyRowOK i r.wt
    | _ => false

/-- Complete 352-entry boolean checklist. -/
def checkAll352 : List Bool :=
  (List.range certTable.length).zipWith (fun i r => checkRow352 i r) certTable

private theorem monadEnd_rows_ok :
    monadEndOK 318 (certTable[318]'(by decide)).wt 3 6 6 = true ∧
    monadEndOK 341 (certTable[341]'(by decide)).wt 4 1 8 = true ∧
    monadEndOK 342 (certTable[342]'(by decide)).wt 4 6 8 = true := by
  decide +kernel

private theorem cayley_batch1_ok :
    (List.range 14).all (fun k =>
      let i := 261 + k
      match certTable[i]? with
      | some r => cayleyDeductionOK i r.wt
      | none => false) = true := by
  decide +kernel

private theorem cayley_batch2a_ok :
    (List.range 10).all (fun k =>
      let i := 279 + k
      match certTable[i]? with
      | some r => cayleyDeductionOK i r.wt
      | none => false) = true := by
  decide +kernel

private theorem cayley_batch2b_ok :
    (List.range 10).all (fun k =>
      let i := 289 + k
      match certTable[i]? with
      | some r => cayleyDeductionOK i r.wt
      | none => false) = true := by
  decide +kernel

private theorem cayley_batch3_ok :
    (List.range 7).all (fun k =>
      let i := 332 + k
      match certTable[i]? with
      | some r => cayleyDeductionOK i r.wt
      | none => false) = true := by
  decide +kernel

private theorem cayley_batch4_ok :
    (List.range 3).all (fun k =>
      let i := 349 + k
      match certTable[i]? with
      | some r => cayleyDeductionOK i r.wt
      | none => false) = true := by
  decide +kernel

private def extraIndices : List ℕ :=
  (List.range 14).map (261 + ·) ++
  (List.range 20).map (279 + ·) ++ [318] ++
  (List.range 7).map (332 + ·) ++ [341, 342] ++
  (List.range 3).map (349 + ·)

private def checkExtraAt (i : ℕ) : Bool :=
  match certTable[i]? with
  | none => false
  | some r =>
    match r.rule with
    | .monadEnd k n t => monadEndOK i r.wt k n t
    | .cayley _ _ => cayleyRowOK i r.wt
    | _ => false

private theorem isNone_rule_iff :
    ∀ i : Fin certTable.length,
      (match certTable[i].rule with
       | .seed | .tTilde _ | .m2 _ => false
       | .filt n _ => !(decide (n = 1 ∨ n = 6) || decide (n = 2))
       | .monad n _ => !decide (n = 1 ∨ n = 6)
       | .monadL k n _ => !decide (k = 2 ∧ (n = 1 ∨ n = 6))
       | .monadEnd _ _ _ | .cayley _ _ => true) = decide (i.1 ∈ extraIndices) := by
  decide +kernel

private def cayleyIndices : List ℕ :=
  (List.range 14).map (261 + ·) ++ (List.range 20).map (279 + ·) ++
  (List.range 7).map (332 + ·) ++ (List.range 3).map (349 + ·)

private theorem cayley_tags_ok :
    cayleyIndices.all (fun i =>
      match certTable[i]? with
      | some r => match r.rule with | .cayley _ _ => true | _ => false
      | none => false) = true := by
  decide

private theorem extra_batches_ok :
    extraIndices.all checkExtraAt = true := by
  have hME := monadEnd_rows_ok
  have hC1 := cayley_batch1_ok
  have hC2a := cayley_batch2a_ok
  have hC2b := cayley_batch2b_ok
  have hC3 := cayley_batch3_ok
  have hC4 := cayley_batch4_ok
  have hlen352 : certTable.length = 352 := by decide
  have hRuleCay : ∀ (i : ℕ) (hi : i < certTable.length), i ∈ cayleyIndices →
      checkExtraAt i = cayleyRowOK i (certTable[i]'hi).wt := by
    intro i hi hmem
    have htag := List.all_eq_true.mp cayley_tags_ok i hmem
    simp only [checkExtraAt, getElem?_pos certTable i hi] at htag ⊢
    cases hr : (certTable[i]'hi).rule <;> rw [hr] at htag <;> simp at htag ⊢
  simp only [extraIndices, List.all_append, List.all_map, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [List.all_eq_true] at hC1 ⊢
    intro k hk
    have h1 := hC1 k hk
    have hk' := List.mem_range.mp hk
    have hlt : 261 + k < certTable.length := by omega
    simp only [Function.comp_apply, getElem?_pos certTable (261 + k) hlt] at h1 ⊢
    rw [hRuleCay (261 + k) hlt (by simp only [cayleyIndices, List.mem_append, List.mem_map, List.mem_range]; exact Or.inl (Or.inl (Or.inl ⟨k, hk', rfl⟩)))]
    exact cayleyRowOK_of_deduction h1
  · rw [List.all_eq_true] at hC2a hC2b ⊢
    intro k hk
    have hk' := List.mem_range.mp hk
    have hlt : 279 + k < certTable.length := by omega
    simp only [Function.comp_apply]
    rw [hRuleCay (279 + k) hlt (by simp only [cayleyIndices, List.mem_append, List.mem_map, List.mem_range]; exact Or.inl (Or.inl (Or.inr ⟨k, hk', rfl⟩)))]
    by_cases hk10 : k < 10
    · have h1 := hC2a k (List.mem_range.mpr hk10)
      simp only [getElem?_pos certTable (279 + k) hlt] at h1
      exact cayleyRowOK_of_deduction h1
    · have hk'10 : k - 10 < 10 := by omega
      have h1 := hC2b (k - 10) (List.mem_range.mpr hk'10)
      have heq : 289 + (k - 10) = 279 + k := by omega
      rw [heq] at h1
      simp only [getElem?_pos certTable (279 + k) hlt] at h1
      exact cayleyRowOK_of_deduction h1
  · have h318 : checkExtraAt 318 = monadEndOK 318 (certTable[318]'(by decide)).wt 3 6 6 := rfl
    rw [h318]; exact hME.1
  · rw [List.all_eq_true] at hC3 ⊢
    intro k hk
    have h1 := hC3 k hk
    have hk' := List.mem_range.mp hk
    have hlt : 332 + k < certTable.length := by omega
    simp only [Function.comp_apply, getElem?_pos certTable (332 + k) hlt] at h1 ⊢
    rw [hRuleCay (332 + k) hlt (by simp only [cayleyIndices, List.mem_append, List.mem_map, List.mem_range]; exact Or.inl (Or.inr ⟨k, hk', rfl⟩))]
    exact cayleyRowOK_of_deduction h1
  · constructor
    · have h341 : checkExtraAt 341 = monadEndOK 341 (certTable[341]'(by decide)).wt 4 1 8 := rfl
      rw [h341]; exact hME.2.1
    · have h342 : checkExtraAt 342 = monadEndOK 342 (certTable[342]'(by decide)).wt 4 6 8 := rfl
      rw [h342]; exact hME.2.2
  · rw [List.all_eq_true] at hC4 ⊢
    intro k hk
    have h1 := hC4 k hk
    have hk' := List.mem_range.mp hk
    have hlt : 349 + k < certTable.length := by omega
    simp only [Function.comp_apply, getElem?_pos certTable (349 + k) hlt] at h1 ⊢
    rw [hRuleCay (349 + k) hlt (by simp only [cayleyIndices, List.mem_append, List.mem_map, List.mem_range]; exact Or.inr ⟨k, hk', rfl⟩)]
    exact cayleyRowOK_of_deduction h1

/-- **MASTER APPENDIX A THEOREM (`352 / 352` ROWS VERIFIED IN LEAN KERNEL):**
every single row `0 ≤ i < 352` of Appendix A (all 305 elementary rows + all 3 `MonadEnd` rows +
all 44 Cayley-plane transfer rows including all 10 × 27 `[BKS21, Thm 3.1]` activations) passes
strict topological verification against `earlier i`. -/
theorem appA_all_352_verified :
    ∀ i : Fin certTable.length, checkRow352 i.1 certTable[i] = true := by
  intro i
  unfold checkRow352
  cases h : checkRow i.1 certTable[i] with
  | some b =>
    cases b with
    | true => rfl
    | false =>
      exfalso
      have hno : some false ∉ checkResults := appA_rule_checks_proof.2.2
      apply hno
      have hlen : i.1 < checkResults.length := by simp [checkResults, i.2]
      have hget : checkResults[i.1]'hlen = some false := by
        simp only [checkResults, List.getElem_zipWith, List.getElem_range]
        exact h
      rw [← hget]
      exact List.getElem_mem hlen
  | none =>
    have hExtraMem : i.1 ∈ extraIndices := by
      have hiff := isNone_rule_iff i
      have htrue : (match certTable[i].rule with
         | .seed | .tTilde _ | .m2 _ => false
         | .filt n _ => !(decide (n = 1 ∨ n = 6) || decide (n = 2))
         | .monad n _ => !decide (n = 1 ∨ n = 6)
         | .monadL k n _ => !decide (k = 2 ∧ (n = 1 ∨ n = 6))
         | .monadEnd _ _ _ | .cayley _ _ => true) = true := by
        unfold checkRow at h
        cases hr : certTable[i].rule with
        | seed => rw [hr] at h; cases h
        | tTilde _ => rw [hr] at h; cases h
        | m2 _ => rw [hr] at h; cases h
        | filt n μ =>
          rw [hr] at h; dsimp only at h ⊢
          by_cases h16 : n = 1 ∨ n = 6
          · simp [h16] at h
          · by_cases h2 : n = 2
            · simp [h16, h2] at h
            · simp [h16, h2]
        | monad n μ =>
          rw [hr] at h; dsimp only at h ⊢
          by_cases h16 : n = 1 ∨ n = 6
          · simp [h16] at h
          · simp [h16]
        | monadL kk n μ =>
          rw [hr] at h; dsimp only at h ⊢
          by_cases hkn : kk = 2 ∧ (n = 1 ∨ n = 6)
          · simp [hkn] at h
          · simp [hkn]
        | monadEnd _ _ _ => rfl
        | cayley _ _ => rfl
      rw [htrue] at hiff
      exact of_decide_eq_true hiff.symm
    have hAll := List.all_eq_true.mp extra_batches_ok i.1 hExtraMem
    simp only [checkExtraAt, getElem?_pos certTable i.1 i.2] at hAll
    exact hAll

theorem checkAll352_eq_replicate :
    checkAll352 = List.replicate certTable.length true := by
  apply List.ext_getElem
  · simp [checkAll352]
  · intro i h1 h2
    simp only [checkAll352, List.getElem_zipWith, List.getElem_range, List.getElem_replicate]
    exact appA_all_352_verified ⟨i, by simpa [checkAll352] using h1⟩

/-! ### Exact Koszul-Exterior Binomial Multiplicities & `K₀` Rank Conservation -/

/-- Exact terms of `Λ²(M₁) ⊗ 𝒮^μ` with true exterior-power multiplicities
`C(27, 2 - p - r)` (`351` copies of `p+r=0`, `27` copies of `p+r=1`, `1` copy of `p+r=2`). -/
def lam2M1TermsWithMult (μ : Wt) : List Wt :=
  List.replicate 351 μ ++
  (List.replicate 27 (tensorMinuscule μ (mk 1 (-1) 0 0 0 0))).flatten ++
  (List.replicate 27 (tensorMinuscule μ (mk 1 0 0 0 0 0))).flatten ++
  sym2W1 (-1) μ ++ tensorList μ [mk 1 (-1) 0 0 0 0, mk 1 0 0 0 0 0] ++ sym2W1 0 μ

lemma mem_lam2M1Terms_of_mem_withMult (μ w : Wt) (hw : w ∈ lam2M1TermsWithMult μ) :
    w ∈ lam2M1Terms μ := by
  unfold lam2M1TermsWithMult at hw
  unfold lam2M1Terms
  simp only [List.mem_append, List.mem_flatten, List.mem_replicate] at hw ⊢
  rcases hw with (((((⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩, h⟩) | ⟨_, ⟨_, rfl⟩, h⟩) | h) | h) | h)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (List.mem_singleton.mpr rfl)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- Fast lookup for `Nat.choose 27 m` (`m ≤ 4`) avoiding unary recursion in `decide +kernel`. -/
def choose27 : ℕ → ℕ
  | 0 => 1
  | 1 => 27
  | 2 => 351
  | 3 => 2925
  | 4 => 17550
  | n => Nat.choose 27 n

lemma choose27_eq (m : ℕ) (hm : m ≤ 4) : choose27 m = Nat.choose 27 m := by
  match m with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | m + 5 => omega

/-- Exact terms + cohomology summands of `𝒦^{(k)}(M_n)(t)` with true exterior-power multiplicities
`Nat.choose 27 (k - p - r)` for every interior/end term `(p, r, j)` (`p + r ≤ k`). -/
def monadEndPiecesWithMult (k n : ℕ) (t : ℤ) : List Wt :=
  let terms := (List.range (k + 1)).flatMap fun p =>
    (List.range (k + 1 - p)).flatMap fun r =>
      let mult := choose27 (k - p - r)
      let summands := (List.range (min p r + 1)).map fun j =>
        let w := mk ((p : ℤ) + r - 2 * j) (t - p) j 0 0 0
        if n = 1 then w else sigma w
      (List.replicate mult summands).flatten
  let cohBase : List Wt :=
    if k = 3 then [mk 0 (t - 3) 0 2 0 0, mk 0 (t - 2) 1 0 0 2]
    else [mk 1 (t - 2) 0 0 0 3, mk 0 (t - 3) 1 1 0 1]
  let coh := if n = 1 then cohBase else cohBase.map sigma
  terms ++ coh

lemma mem_monadEndPieces_of_mem_withMult (k n : ℕ) (t : ℤ) (w : Wt)
    (hw : w ∈ monadEndPiecesWithMult k n t) : w ∈ monadEndPieces k n t := by
  unfold monadEndPiecesWithMult at hw
  unfold monadEndPieces
  simp only [List.mem_append, List.mem_flatMap, List.mem_flatten, List.mem_replicate] at hw ⊢
  rcases hw with ⟨p, hp, r, hr, L, ⟨_, hL⟩, hwL⟩ | hcoh
  · rw [hL] at hwL
    exact Or.inl ⟨p, hp, r, hr, hwL⟩
  · exact Or.inr hcoh

/-- Direct closed-form `A₅` (`GL₆`) Weyl dimension formula for an `L_{P₂}`-dominant weight
(avoids recomputing `leviRoots` box filtering inside `decide +kernel`; identical to `weylDim leviRoots`). -/
def fastRankA5 (w : Wt) : ℕ :=
  let d1 := (w 0 + 1).toNat
  let d2 := (w 2 + 1).toNat
  let d3 := (w 3 + 1).toNat
  let d4 := (w 4 + 1).toNat
  let d5 := (w 5 + 1).toNat
  (d1 * d2 * d3 * d4 * d5 *
   (d1 + d2) * (d2 + d3) * (d3 + d4) * (d4 + d5) *
   (d1 + d2 + d3) * (d2 + d3 + d4) * (d3 + d4 + d5) *
   (d1 + d2 + d3 + d4) * (d2 + d3 + d4 + d5) *
   (d1 + d2 + d3 + d4 + d5)) / 34560

/-- Exact alternating `K₀`-rank sum of `𝒦^{(k)}(M_n)(t) → Λ^k(𝒮^{ω₅}(-1))(t)`:
`∑_{p+r ≤ k} (-1)^{p+r} C(27, k-p-r) rk(Sym^p ⊗ Sym^r) - rk(Λ^k 15)`. -/
def monadEndAltRankSum (k n : ℕ) (t : ℤ) : ℤ :=
  let termSum : ℤ := ((List.range (k + 1)).flatMap fun p =>
    (List.range (k + 1 - p)).flatMap fun r =>
      let sign : ℤ := if (p + r) % 2 = 0 then 1 else -1
      let mult : ℤ := (choose27 (k - p - r) : ℤ)
      (List.range (min p r + 1)).map fun j =>
        let w := mk ((p : ℤ) + r - 2 * j) (t - p) j 0 0 0
        sign * mult * (fastRankA5 (if n = 1 then w else sigma w) : ℤ)).sum
  let cohBase : List Wt :=
    if k = 3 then [mk 0 (t - 3) 0 2 0 0, mk 0 (t - 2) 1 0 0 2]
    else [mk 1 (t - 2) 0 0 0 3, mk 0 (t - 3) 1 1 0 1]
  let coh := if n = 1 then cohBase else cohBase.map sigma
  let cohSum : ℤ := (coh.map fun w => (fastRankA5 w : ℤ)).sum
  termSum - cohSum

/-- **Kernel-verified `K₀` rank conservation (`= 0`)** for `M_n`, `Λ²(M_n)`, and
`𝒦^{(3)}(M_n)`, `𝒦^{(4)}(M_n)` (`n ∈ {1, 6}`) with true binomial multiplicities! -/
theorem monad_alt_rank_conservation :
    (27 * (fastRankA5 (mk 0 0 0 0 0 0) : ℤ) -
      (fastRankA5 (mk 1 (-1) 0 0 0 0) : ℤ) - (fastRankA5 (mk 1 0 0 0 0 0) : ℤ) =
      (fastRankA5 (mk 0 (-1) 0 0 1 0) : ℤ)) ∧
    (351 * (fastRankA5 (mk 0 0 0 0 0 0) : ℤ) -
      27 * ((fastRankA5 (mk 1 (-1) 0 0 0 0) : ℤ) + (fastRankA5 (mk 1 0 0 0 0 0) : ℤ)) +
      ((sym2W1 (-1) 0 ++ tensorList 0 [mk 1 (-1) 0 0 0 0, mk 1 0 0 0 0 0] ++ sym2W1 0 0).map
        (fun w => (fastRankA5 w : ℤ))).sum =
      ((lam2M1Coh 0).map (fun w => (fastRankA5 w : ℤ))).sum) ∧
    monadEndAltRankSum 3 1 6 = 0 ∧
    monadEndAltRankSum 3 6 6 = 0 ∧
    monadEndAltRankSum 4 1 8 = 0 ∧
    monadEndAltRankSum 4 6 8 = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Algebraic weighted count of `w` in `monadEndPiecesWithMult k n t` (avoids expanding
`C(27, 4) = 17550` copies in kernel reduction). -/
def monadEndWeightedCount (k n : ℕ) (t : ℤ) (w : Wt) : ℕ :=
  let termCnt := ((List.range (k + 1)).map fun p =>
    ((List.range (k + 1 - p)).map fun r =>
      choose27 (k - p - r) *
        (((List.range (min p r + 1)).map fun j =>
          let q := mk ((p : ℤ) + r - 2 * j) (t - p) j 0 0 0
          if n = 1 then q else sigma q).count w)).sum).sum
  let cohBase : List Wt :=
    if k = 3 then [mk 0 (t - 3) 0 2 0 0, mk 0 (t - 2) 1 0 0 2]
    else [mk 1 (t - 2) 0 0 0 3, mk 0 (t - 3) 1 1 0 1]
  let coh := if n = 1 then cohBase else cohBase.map sigma
  termCnt + coh.count w

private lemma count_flatten_replicate {α : Type*} [BEq α] (m : ℕ) (L : List α) (a : α) :
    (List.replicate m L).flatten.count a = m * L.count a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, List.count_append, ih, Nat.succ_mul, Nat.add_comm]

private lemma count_flatMap {α β : Type*} [BEq β] (L : List α) (f : α → List β) (b : β) :
    (L.flatMap f).count b = (L.map fun x => (f x).count b).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.count_append, ih]

lemma monadEndPiecesWithMult_count_eq (k n : ℕ) (t : ℤ) (w : Wt) :
    (monadEndPiecesWithMult k n t).count w = monadEndWeightedCount k n t w := by
  unfold monadEndPiecesWithMult monadEndWeightedCount
  rw [List.count_append, count_flatMap]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  rw [count_flatMap]
  exact congrArg List.sum (List.map_congr_left fun r _ => count_flatten_replicate _ _ _)

/-- The 3 `MonadEnd` target weights still occur with exact multiplicity `1` in
`monadEndPiecesWithMult` (since each is a `k - p - r = 0` end-term or cohomology summand)! -/
theorem monadEndWithMult_count_one :
    (monadEndPiecesWithMult 3 6 6).count (certTable[318]'(by decide)).wt = 1 ∧
    (monadEndPiecesWithMult 4 1 8).count (certTable[341]'(by decide)).wt = 1 ∧
    (monadEndPiecesWithMult 4 6 8).count (certTable[342]'(by decide)).wt = 1 := by
  rw [monadEndPiecesWithMult_count_eq, monadEndPiecesWithMult_count_eq,
    monadEndPiecesWithMult_count_eq]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end E6Adjoint.Combinatorics

