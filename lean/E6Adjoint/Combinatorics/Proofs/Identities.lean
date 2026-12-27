-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Combinatorics.Defs.BBW
public import Mathlib.Algebra.Group.Commute.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Group

@[expose] public section

/-!
# Duality, the Gram form and the functor relations

Write the Levi word out coordinate by coordinate. For the functor relations, first
square the sixth-power identity, use the resulting twelfth power to eliminate the
negative power in the Serre relation, and finally cancel the shift.
-/

namespace E6Adjoint.Combinatorics

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

theorem sec_2_1_dual_proof :
    (∀ lam : Wt, dualL lam = -(w0L lam)) ∧
    dualL (mk 1 0 0 0 0 0) = mk 0 (-1) 0 0 0 1 ∧ dualL (mk 0 0 0 0 0 1) = mk 1 (-1) 0 0 0 0 ∧
    dualL (mk 0 (-1) 0 1 0 0) = mk 0 (-2) 0 1 0 0 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro lam
  funext i
  fin_cases i <;> simp [dualL, w0L, w0LWord, refl, cartan, mk] <;> ring

theorem prop_3_4_pos_def_proof (x₁ x₂ : ℤ) (h : x₁ ≠ 0 ∨ x₂ ≠ 0) :
    0 < x₁ * 1 * x₁ + x₁ * 1 * x₂ + x₂ * 0 * x₁ + x₂ * 1 * x₂ := by
  rcases h with h | h
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg x₂, sq_nonneg (x₁ + x₂)]
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg x₁, sq_nonneg (x₁ + x₂)]

theorem thm_1_2_2_functor_identities_proof {G : Type*} [Group G] (τ S σ sh : G)
    (hsh : ∀ g : G, Commute sh g) (hS : S = τ ^ (-11 : ℤ) * sh ^ (21 : ℤ))
    (h6 : τ ^ 6 = σ * sh ^ 11) (hσ : σ ^ 2 = 1) :
    τ = S * sh ∧ τ ^ 12 = sh ^ 22 ∧ S ^ 6 = σ * sh ^ 5 ∧ S ^ 12 = sh ^ 10 := by
  have square (n : ℕ) : (σ * sh ^ n) ^ 2 = sh ^ (n * 2) := by
    rw [((hsh σ).pow_left n).symm.mul_pow, hσ, one_mul, pow_mul]
  have htwelve : τ ^ 12 = sh ^ 22 := by
    rw [show 12 = 6 * 2 from rfl, pow_mul, h6, square]
  have hs : S * sh = τ := by
    rw [hS, mul_assoc, show sh ^ (21 : ℤ) = sh ^ (21 : ℕ) from zpow_natCast sh 21,
      ← pow_succ, show 21 + 1 = 22 from rfl, ← htwelve]
    group
  have hsix : S ^ 6 = σ * sh ^ 5 := by
    apply mul_right_cancel (b := sh ^ 6)
    calc
      S ^ 6 * sh ^ 6 = (S * sh) ^ 6 := ((hsh S).symm.mul_pow _).symm
      _ = σ * sh ^ 11 := by rw [hs, h6]
      _ = σ * sh ^ 5 * sh ^ 6 := by rw [mul_assoc, ← pow_add]
  exact ⟨hs.symm, htwelve, hsix, by
    rw [show 12 = 6 * 2 from rfl, pow_mul, hsix, square]⟩

end E6Adjoint.Combinatorics
