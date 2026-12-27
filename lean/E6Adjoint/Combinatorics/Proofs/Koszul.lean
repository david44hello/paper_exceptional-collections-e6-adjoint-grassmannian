-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Combinatorics.Defs.Koszul
public import E6Adjoint.Combinatorics.Proofs.RuleOrbits

@[expose] public section

/-!
# Koszul target families

A twist changes only the coordinate at the omitted vertex. Consequently it
commutes with every simple reflection in the Levi subgroup, and the orbit
enumeration can be done before applying the eight twists.
-/

namespace E6Adjoint.Combinatorics

set_option maxHeartbeats 500000
set_option maxRecDepth 16000

private theorem twistInjective (t : ℤ) : Function.Injective (twist t) := by
  intro x y h
  funext i
  have e := congrFun h i
  by_cases hi : i = 1 <;> simpa [twist, hi] using e

private theorem reflectTwist (t : ℤ) (i : Fin 6) (hi : i ≠ 1) (μ : Wt) :
    refl i (twist t μ) = twist t (refl i μ) := by
  funext j
  by_cases hj : j = 1 <;> simp [refl, twist, hi, hj]
  omega

private theorem orbitTwistAux (t : ℤ) (n : ℕ) (S : List Wt) :
    leviOrbitAux n (S.map (twist t)) = (leviOrbitAux n S).map (twist t) := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    rw [leviOrbitAux, leviOrbitAux, ← ih, ← List.dedup_map_of_injective (twistInjective t)]
    simp only [List.flatMap_map, List.map_flatMap, List.map_append, List.map_cons, List.map_nil,
      reflectTwist t 0 (by decide), reflectTwist t 2 (by decide), reflectTwist t 3 (by decide),
      reflectTwist t 4 (by decide), reflectTwist t 5 (by decide)]

theorem leviOrbit_twist (t : ℤ) (μ : Wt) :
    leviOrbit (twist t μ) = (leviOrbit μ).map (twist t) :=
  orbitTwistAux t 16 [μ]

theorem prop_4_1_koszul_acyclic_proof : ∀ L ∈ lamDual.drop 1, bbw L = .singular := by
  decide +kernel

theorem prop_4_1_targets_proof :
    KO.dedup.length = 51 ∧ KU.dedup.length = 91 ∧ KT.dedup.length = 132 ∧
    (KO ++ KU ++ KT).dedup.length = 153 := by
  simp only [KU, KT, tensorMinuscule, leviOrbit_twist]
  rw [RuleEval.orbit_eq]
  decide +kernel

end E6Adjoint.Combinatorics
