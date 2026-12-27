-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Combinatorics.Defs.Roots
public import E6Adjoint.Combinatorics.Defs.BBW
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Root data of `E₆` and `X = E₆/P₂`: root counts, Fano index, ranks and dimensions

* The `36` positive roots of `E₆` and the `15` positive roots of the Levi factor `A₅` of `P₂`
  are listed explicitly (`rootData_posRoots_eq`, `rootData_leviRoots_eq`). The list of positive
  roots is checked against the definition `posRoots` (a filter over `4⁶ = 4096` vectors) by
  kernel evaluation, after replacing the double sum `rootNorm` by the equal quadratic polynomial
  `rootData_normPoly`, which the kernel evaluates faster.
* All other numerical facts (root counts, the highest root, the sum of the roots with nonzero
  `α₂`-coefficient, closure of the root set under the simple reflections, Weyl dimension
  formulas, binomial coefficients, a tensor product decomposition) are then decided by kernel
  evaluation on the explicit lists.
* Twisting by `𝒪_X(t)` adds `t ω₂`, and every positive root of the Levi factor has zero
  `α₂`-coefficient, so the twist does not change any factor `⟨λ + ρ, β^∨⟩` of the Weyl dimension
  formula of the Levi factor (`rootData_rankL_twist`).
-/

namespace E6Adjoint.Combinatorics

set_option maxRecDepth 100000

/-! ## The positive roots, explicitly -/

/-- The `36` positive roots of `E₆` in simple-root coordinates, in the lexicographic order in
which `posRoots` lists them. -/
def rootData_posRootsList : List Wt :=
  [mk 0 0 0 0 0 1, mk 0 0 0 0 1 0, mk 0 0 0 0 1 1, mk 0 0 0 1 0 0, mk 0 0 0 1 1 0,
   mk 0 0 0 1 1 1, mk 0 0 1 0 0 0, mk 0 0 1 1 0 0, mk 0 0 1 1 1 0, mk 0 0 1 1 1 1,
   mk 0 1 0 0 0 0, mk 0 1 0 1 0 0, mk 0 1 0 1 1 0, mk 0 1 0 1 1 1, mk 0 1 1 1 0 0,
   mk 0 1 1 1 1 0, mk 0 1 1 1 1 1, mk 0 1 1 2 1 0, mk 0 1 1 2 1 1, mk 0 1 1 2 2 1,
   mk 1 0 0 0 0 0, mk 1 0 1 0 0 0, mk 1 0 1 1 0 0, mk 1 0 1 1 1 0, mk 1 0 1 1 1 1,
   mk 1 1 1 1 0 0, mk 1 1 1 1 1 0, mk 1 1 1 1 1 1, mk 1 1 1 2 1 0, mk 1 1 1 2 1 1,
   mk 1 1 1 2 2 1, mk 1 1 2 2 1 0, mk 1 1 2 2 1 1, mk 1 1 2 2 2 1, mk 1 1 2 3 2 1,
   mk 1 2 2 3 2 1]

/-- The `15` positive roots of the Levi factor (type `A₅`): those with zero `α₂`-coefficient. -/
def rootData_leviRootsList : List Wt :=
  [mk 0 0 0 0 0 1, mk 0 0 0 0 1 0, mk 0 0 0 0 1 1, mk 0 0 0 1 0 0, mk 0 0 0 1 1 0,
   mk 0 0 0 1 1 1, mk 0 0 1 0 0 0, mk 0 0 1 1 0 0, mk 0 0 1 1 1 0, mk 0 0 1 1 1 1,
   mk 1 0 0 0 0 0, mk 1 0 1 0 0 0, mk 1 0 1 1 0 0, mk 1 0 1 1 1 0, mk 1 0 1 1 1 1]

/-- The norm `(c, c)` of `∑ cᵢαᵢ` written out as a quadratic polynomial: `2 ∑ cᵢ²` minus `2 cᵢcⱼ`
for each of the five edges `{1,3}, {2,4}, {3,4}, {4,5}, {5,6}` of the Dynkin diagram. -/
def rootData_normPoly (c : Wt) : ℤ :=
  2 * (c 0 * c 0 + c 1 * c 1 + c 2 * c 2 + c 3 * c 3 + c 4 * c 4 + c 5 * c 5)
  - 2 * (c 0 * c 2 + c 1 * c 3 + c 2 * c 3 + c 3 * c 4 + c 4 * c 5)

theorem rootData_rootNorm_eq (c : Wt) : rootNorm c = rootData_normPoly c := by
  simp only [rootNorm, rootData_normPoly, Fin.sum_univ_six, cartan]
  simp
  ring

/-- The definition `posRoots` evaluates to the explicit list of `36` positive roots. -/
theorem rootData_posRoots_eq : posRoots = rootData_posRootsList := by
  unfold posRoots
  rw [List.filter_congr (q := fun c => (List.finRange 6).any (fun i => c i ≠ 0) &&
      decide (rootData_normPoly c = 2)) (fun c _ => by rw [rootData_rootNorm_eq])]
  decide +kernel

/-- The definition `leviRoots` evaluates to the explicit list of `15` Levi roots. -/
theorem rootData_leviRoots_eq : leviRoots = rootData_leviRootsList := by
  unfold leviRoots
  rw [rootData_posRoots_eq]
  decide +kernel

theorem rootData_rankL_eq : rankL = weylDim rootData_leviRootsList := by
  unfold rankL
  rw [rootData_leviRoots_eq]

theorem rootData_dimE6_eq : dimE6 = weylDim rootData_posRootsList := by
  unfold dimE6
  rw [rootData_posRoots_eq]

/-! ## Twisting by `𝒪_X(t)` does not change the rank -/

/-- For a root `β` with zero `α₂`-coefficient, `⟨λ + tω₂ + ρ, β^∨⟩ = ⟨λ + ρ, β^∨⟩`. -/
theorem rootData_pair_twist (t : ℤ) (μ c : Wt) (hc : c 1 = 0) :
    pair (twist t μ + rho) c = pair (μ + rho) c := by
  simp [pair, twist, Fin.sum_univ_six, hc]

/-- The rank of `𝒮^λ` does not change under twisting by `𝒪_X(t)`. -/
theorem rootData_rankL_twist (t : ℤ) (μ : Wt) : rankL (twist t μ) = rankL μ := by
  unfold rankL weylDim
  congr 1
  refine List.map_congr_left fun c hc => ?_
  have hcoord : c 1 = 0 := by
    unfold leviRoots at hc
    simpa using (List.mem_filter.mp hc).2
  rw [rootData_pair_twist t μ c hcoord]

/-! ## The root system -/

/-- `E₆` has `36` positive roots, the Levi factor `A₅` has `15`, their difference is `21`, and the
highest root `α₁ + 2α₂ + 2α₃ + 3α₄ + 2α₅ + α₆` is a positive root equal to `ω₂`. -/
theorem sec_2_1_root_data_proof :
    posRoots.length = 36 ∧ leviRoots.length = 15 ∧ posRoots.length - leviRoots.length = 21 ∧
    mk 1 2 2 3 2 1 ∈ posRoots ∧ ofRootCoords (mk 1 2 2 3 2 1) = omega 1 := by
  rw [rootData_leviRoots_eq, rootData_posRoots_eq]
  decide +kernel

/-- The sum of the `21` positive roots with nonzero `α₂`-coefficient is `11 ω₂`. -/
theorem sec_1_fano_index_proof :
    ((posRoots.filter fun c => c 1 ≠ 0).map ofRootCoords).sum = mk 0 11 0 0 0 0 := by
  rw [rootData_posRoots_eq]
  decide +kernel

/-- The `72` roots of `E₆` are distinct, contain `ω₂`, and are permuted by the simple
reflections. -/
theorem sec_1_K0_rank_proof :
    let roots := (posRoots ++ posRoots.map (fun c => -c)).map ofRootCoords
    roots.length = 72 ∧ roots.Nodup ∧ omega 1 ∈ roots ∧
      ∀ μ ∈ roots, ∀ i : Fin 6, refl i μ ∈ roots := by
  rw [rootData_posRoots_eq]
  decide +kernel

/-! ## Ranks and dimensions -/

/-- Ranks of the Levi representations of highest weights `0`, `kω₁`, `kω₆` (`k = 1, 2, 3`),
`ω₅`, `ω₃`, `ω₄`, `ω₁ + ω₆`, and invariance of the rank under twisting. -/
theorem sec_2_1_ranks_proof :
    rankL (mk 0 0 0 0 0 0) = 1 ∧
    rankL (mk 1 0 0 0 0 0) = 6 ∧ rankL (mk 2 0 0 0 0 0) = 21 ∧ rankL (mk 3 0 0 0 0 0) = 56 ∧
    rankL (mk 0 0 0 0 0 1) = 6 ∧ rankL (mk 0 0 0 0 0 2) = 21 ∧ rankL (mk 0 0 0 0 0 3) = 56 ∧
    rankL (mk 0 0 0 0 1 0) = 15 ∧ rankL (mk 0 0 1 0 0 0) = 15 ∧ rankL (mk 0 0 0 1 0 0) = 20 ∧
    rankL (mk 1 0 0 0 0 1) = 35 ∧ ∀ (t : ℤ) (μ : Wt), rankL (twist t μ) = rankL μ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rootData_rankL_twist⟩ <;>
    (rw [rootData_rankL_eq]; decide +kernel)

/-- Rank counts of the graded pieces: `6 + 15 + 6 = 27 = dim V(ω₁) = dim V(ω₆)`,
`1 + 20 + (35 + 1) + 20 + 1 = 78 = dim V(ω₂)`, and `78 + 1 - 22 - 22 = 35`. -/
theorem prop_2_1_ranks_proof :
    rankL (mk 1 (-1) 0 0 0 0) + rankL (mk 0 (-1) 0 0 1 0) + rankL (mk 1 0 0 0 0 0) =
      dimE6 (mk 1 0 0 0 0 0) ∧
    rankL (mk 0 (-1) 0 0 0 1) + rankL (mk 0 (-1) 1 0 0 0) + rankL (mk 0 0 0 0 0 1) =
      dimE6 (mk 0 0 0 0 0 1) ∧
    rankL (mk 0 (-1) 0 0 0 0) + rankL (mk 0 (-2) 0 1 0 0) +
        (rankL (mk 1 (-1) 0 0 0 1) + rankL (mk 0 0 0 0 0 0)) + rankL (mk 0 (-1) 0 1 0 0) +
        rankL (mk 0 1 0 0 0 0) = dimE6 (mk 0 1 0 0 0 0) ∧
    dimE6 (mk 0 1 0 0 0 0) + 1 - 22 - 22 = rankL (mk 1 (-1) 0 0 0 1) := by
  rw [rootData_rankL_eq, rootData_dimE6_eq]
  decide +kernel

/-- Ranks of the summands of the exterior powers `Λ²`, `Λ³`, `Λ⁴` of a rank-`15` bundle add up to
`C(15, 2) = 105`, `C(15, 3) = 455`, `C(15, 4) = 1365`. -/
theorem prop_2_2_ranks_proof :
    rankL (mk 0 (-2) 0 1 0 1) = 105 ∧ (105 : ℚ) = Nat.choose 15 2 ∧
    rankL (mk 0 (-3) 0 2 0 0) = 175 ∧ rankL (mk 0 (-2) 1 0 0 2) = 280 ∧
      (175 + 280 : ℚ) = Nat.choose 15 3 ∧
    rankL (mk 1 (-2) 0 0 0 3) = 315 ∧ rankL (mk 0 (-3) 1 1 0 1) = 1050 ∧
      (315 + 1050 : ℚ) = Nat.choose 15 4 := by
  rw [rootData_rankL_eq]
  decide +kernel

/-! ## A tensor product -/

/-- `𝒮^{ω₁} ⊗ 𝒮^{ω₆} ≅ 𝒮^{ω₁+ω₆} ⊕ 𝒪_X(1)`. -/
theorem sec_2_1_tensor_w1_w6_proof :
    (tensorMinuscule (mk 1 0 0 0 0 0) (mk 0 0 0 0 0 1)).Perm [mk 1 0 0 0 0 1, mk 0 1 0 0 0 0] := by
  decide +kernel

end E6Adjoint.Combinatorics
