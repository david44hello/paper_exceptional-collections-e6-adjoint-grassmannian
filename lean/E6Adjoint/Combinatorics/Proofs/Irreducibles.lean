-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Combinatorics.Defs.Collection
public import E6Adjoint.Combinatorics.Defs.Tables

@[expose] public section

/-!
# The cohomology profiles in Lemma 3.1

Each argument runs over a finite set. Computing the entire profile of each Pieri list
includes the singular summands and checks that no case exhausts the reflection bound.
-/

namespace E6Adjoint.Combinatorics

-- The long products of finite decidable propositions exceed the default instance size.
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000
set_option maxRecDepth 8000

theorem lemma_3_1_1_proof (t : Fin 11) :
    extIrr (.O, (t : ℤ)) (.O, 0) = if t = 0 then some [(0, 0)] else some [] := by
  revert t
  decide +kernel

theorem lemma_3_1_2_proof (a : Fin 3) (t : Fin 11) :
    extIrr (.S1 (a + 1), (t : ℤ)) (.O, 0) = some [] ∧
    extIrr (.S6 (a + 1), (t : ℤ)) (.O, 0) = some [] ∧
    extIrr (.O, (t : ℤ)) (.S1 (a + 1), 0) =
      (if t = 0 then some [(0, mk ((a : ℤ) + 1) 0 0 0 0 0)] else some []) ∧
    extIrr (.O, (t : ℤ)) (.S6 (a + 1), 0) =
      (if t = 0 then some [(0, mk 0 0 0 0 0 ((a : ℤ) + 1))] else some []) := by
  revert a t
  decide +kernel

theorem lemma_3_1_3_proof (a b : Fin 3) (t : Fin 11) :
    extIrr (.S1 (a + 1), (t : ℤ)) (.S1 (b + 1), 0) = lemma_3_1_3_expected (a + 1) (b + 1) t ∧
    extIrr (.S6 (a + 1), (t : ℤ)) (.S6 (b + 1), 0) =
      (lemma_3_1_3_expected (a + 1) (b + 1) t).map (List.map fun p => (p.1, sigma p.2)) := by
  revert a b t
  decide +kernel

theorem lemma_3_1_4_proof (a b : Fin 3) (t : Fin 11) :
    extIrr (.S1 (a + 1), (t : ℤ)) (.S6 (b + 1), 0) = lemma_3_1_4_expected (a + 1) (b + 1) t ∧
    extIrr (.S6 (a + 1), (t : ℤ)) (.S1 (b + 1), 0) = lemma_3_1_4_expected (a + 1) (b + 1) t := by
  revert a b t
  decide +kernel

theorem lemma_3_1_neg_proof :
    (∀ a b : Fin 3, ∀ t ∈ ([-2, -1] : List ℤ), ∀ K ∈ ([.S1 (b + 1), .S6 (b + 1)] : List Kind),
      (extIrr (.S1 (a + 1), t) (K, 0)).map (fun L => L.all fun p => p.1 = 0) = some true ∧
      (extIrr (.S6 (a + 1), t) (K.sigma, 0)).map (fun L => L.all fun p => p.1 = 0) = some true) ∧
    (∀ X ∈ ([(.S1 3, -2), (.S1 3, -1), (.S1 2, -1)] : List Obj),
      extIrr X (.O, 0) = some [] ∧ extIrr (X.1.sigma, X.2) (.O, 0) = some [] ∧
      ∀ b : Fin 3, extIrr X (.S6 (b + 1), 0) = some [] ∧
        extIrr (X.1.sigma, X.2) (.S1 (b + 1), 0) = some []) ∧
    extIrr (.S1 3, -1) (.S1 1, 0) = some [] ∧ extIrr (.S6 3, -1) (.S6 1, 0) = some [] := by
  decide +kernel

end E6Adjoint.Combinatorics
