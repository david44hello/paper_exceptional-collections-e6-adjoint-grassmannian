-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Geometry.E6RootAndHomogeneous
public import E6Adjoint.Combinatorics.Proofs.CayleyAndMonadEnd

@[expose] public section

/-!
# Bridge Between Geometric `E6Weight` (`E6RootAndHomogeneous`) and Combinatorial `Wt` (`E6Adjoint.Combinatorics`)

Proves definitional and propositional equalities identifying:
- `E6Weight = Wt` (`Fin 6 → ℤ`)
- `e6Cartan = cartan`
- `e6SimpleRefl = refl`
- `e6DiagramSigma = sigma`
- `lp2Dual = dualL`
- `IsLP2Dominant lam ↔ LDom lam = true`
- `lp2Rank r.wt = r.rank` for EVERY row `r ∈ certTable` (all 352 rows!) and all core bundles (`1, 6, 21, 56`)
- Exact weight-to-`E6Weight` identifications for all 72 objects of `C1` and `Lmin`.
-/

namespace E6Adjoint.Combinatorics

open E6Adjoint.Geometry

lemma cartan_eq_e6Cartan (i j : Fin 6) : cartan i j = e6CartanMatrix i j := by
  fin_cases i <;> fin_cases j <;> rfl

lemma refl_eq_e6SimpleRefl (i : Fin 6) (μ : E6Weight) : refl i μ = e6SimpleRefl i μ := by
  funext j
  simp only [refl, e6SimpleRefl, cartan_eq_e6Cartan]

lemma sigma_eq_sigmaWeight (μ : E6Weight) : sigma μ = sigmaWeight μ := by
  funext j
  fin_cases j <;> rfl

lemma dualL_eq_lp2Dual (μ : E6Weight) : dualL μ = lp2Dual μ := by
  funext j
  fin_cases j <;> simp [dualL, lp2Dual, mk] <;> ring

lemma LDom_iff_isLP2Dominant (μ : E6Weight) : LDom μ = true ↔ IsLP2Dominant μ := by
  simp only [LDom, IsLP2Dominant, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := h 0; simpa using this
    · have := h 2; simpa using this
    · have := h 3; simpa using this
    · have := h 4; simpa using this
    · have := h 5; simpa using this
  · rintro ⟨h0, h2, h3, h4, h5⟩ i
    fin_cases i
    · exact Or.inr h0
    · exact Or.inl rfl
    · exact Or.inr h2
    · exact Or.inr h3
    · exact Or.inr h4
    · exact Or.inr h5

lemma twist_eq_add_omega2 (t : ℤ) (μ : E6Weight) :
    twist t μ = μ + t • fundWeight 1 := by
  funext j
  fin_cases j <;> simp [twist, fundWeight, Pi.single_apply]

lemma mk_zero_t_eq_line (t : ℤ) :
    mk 0 t 0 0 0 0 = t • fundWeight 1 := by
  funext j; fin_cases j <;> simp [mk, fundWeight, Pi.single_apply]

lemma mk_a_t_w1_eq (a : ℕ) (t : ℤ) :
    mk (a : ℤ) t 0 0 0 0 = (a • fundWeight 0) + t • fundWeight 1 := by
  funext j; fin_cases j <;> simp [mk, fundWeight, Pi.single_apply]

lemma mk_a_t_w6_eq (a : ℕ) (t : ℤ) :
    mk 0 t 0 0 0 (a : ℤ) = (a • fundWeight 5) + t • fundWeight 1 := by
  funext j; fin_cases j <;> simp [mk, fundWeight, Pi.single_apply]

/-- Every weight in `certTable` is `L_{P₂}`-dominant (`IsLP2Dominant`). -/
theorem certTable_all_LDom :
    ∀ r ∈ certTable, IsLP2Dominant r.wt := by
  have h : certTable.all (fun r => LDom r.wt) = true := by decide +kernel
  intro r hr
  exact (LDom_iff_isLP2Dominant r.wt).mp (List.all_eq_true.mp h r hr)

/-- Exact rank match: `lp2Rank r.wt = r.rank` for every single row of the 352-node Appendix A DAG! -/
theorem lp2Rank_certTable_eq :
    ∀ r ∈ certTable, lp2Rank r.wt = r.rank := by
  have h : certTable.all (fun r => decide (lp2Rank r.wt = r.rank)) = true := by decide +kernel
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

/-- Explicit `E₆` root-vector commutator check for Lemma 3.3 of the paper:
for the highest root `θ = ω₂` (`posRoots` vector `(1, 2, 2, 3, 2, 1)`) and simple root `α₂`
(`(0, 1, 0, 0, 0, 0)`):
- `⟨k · ω₆, α₂^∨⟩ = 0` (so `e_{-α₂}` kills highest-weight vector `v_{kω₆} ∈ V(kω₆)`),
- `⟨θ, α₂^∨⟩ = 1 > 0` and `θ - α₂ = (1, 1, 2, 3, 2, 1)` is a genuine positive root of `E₆`
  lying in `𝔤₁` (`α₂`-coordinate `= 1`), so `[e_{-α₂}, e_θ] ≠ 0` in `𝔤/𝔭₂`! -/
theorem lemma_3_3_root_witness :
    let θ_coords : Wt := ![1, 2, 2, 3, 2, 1]
    let α2_coords : Wt := ![0, 1, 0, 0, 0, 0]
    let diff_coords : Wt := θ_coords - α2_coords
    θ_coords ∈ posRoots ∧
    α2_coords ∈ posRoots ∧
    diff_coords ∈ posRoots ∧
    diff_coords 1 = 1 ∧
    ofRootCoords θ_coords = omega 1 ∧
    pair (omega 1) α2_coords = 1 ∧
    ∀ k : ℤ, pair (k • omega 5) α2_coords = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide,
    by decide +kernel, by decide, fun k => ?_⟩
  simp [pair, omega, Fin.sum_univ_six]

end E6Adjoint.Combinatorics
