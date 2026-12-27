-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import E6Adjoint.Combinatorics.Defs.Checks

@[expose] public section

/-!
# Critical twists in Lemma 3.3

The middle cohomology of M₂ is a summand of End(S^ω₁). Tensoring twice
with minuscule factors lets us test acyclicity without treating the adjoint
representation of the Levi as minuscule.
-/

namespace E6Adjoint.Combinatorics

set_option maxHeartbeats 800000
set_option maxRecDepth 8000

/-- For a Levi-dominant weight this is the condition of being trivial or
fundamental on the semisimple part A₅. The central twist is unrestricted. -/
def LeviMinuscule (w : Wt) : Prop :=
  w 0 + w 2 + w 3 + w 4 + w 5 ≤ 1

/-- The orbit formula only applies when its second argument is minuscule. -/
def SingleTensor (x y : Wt) (pieces : List Wt) : Prop :=
  (LeviMinuscule y ∧ pieces = tensorMinuscule x y) ∨
  (LeviMinuscule x ∧ pieces = tensorMinuscule y x)

/-- A list computing either the product itself or a direct sum containing it.
In the second case the factor y occurs in the tensor product of the listed
dominant minuscule factors. This criterion suffices for *vanishing* only. -/
def TensorCover (x y : Wt) (pieces : List Wt) : Prop :=
  SingleTensor x y pieces ∨
    ∃ factors : List Wt, (∀ g ∈ factors, LDom g = true ∧ LeviMinuscule g) ∧
      y ∈ tensorList 0 factors ∧ pieces = tensorList x factors

theorem grT_minuscule {g : Wt} (hg : g ∈ grT) :
    LeviMinuscule g ∧ ∀ d : ℤ, LeviMinuscule (dualL (twist d g)) := by
  simp only [grT, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp [LeviMinuscule, dualL, twist, mk]

/-- The two minuscule factors of End(S^ω₁). -/
def adjFactors : List Wt := [mk 1 0 0 0 0 0, mk 0 (-1) 0 0 0 1]

theorem adjSummand : mk 1 (-1) 0 0 0 1 ∈ tensorList 0 adjFactors := by
  decide +kernel

theorem adjCover (x : Wt) :
    TensorCover x (mk 1 (-1) 0 0 0 1) (tensorList x adjFactors) := by
  refine Or.inr ⟨adjFactors, ?_, adjSummand, rfl⟩
  intro g hg
  simp only [adjFactors, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> unfold LeviMinuscule <;> decide +kernel

/-- Six absolute BBW computations. All terms of the tensor product vanish,
including both the trace and the trace-free summand. -/
theorem critical_tensor_acyclic : ∀ i : Fin 3,
    let a : ℤ := i.val + 1
    extProfile (tensorList (dualL (mk a (1-a) 0 0 0 0)) adjFactors) = some [] ∧
    extProfile (tensorList (dualL (mk 0 (1-a) 0 0 0 a)) adjFactors) = some [] := by
  decide +kernel

/-- The only self-Ext term for the seven irreducible generator types is
the trivial representation in degree zero. Twists cancel before evaluation. -/
theorem self_profile (X : Obj)
    (h : X.1 = .O ∨ ∃ a, 1 ≤ a ∧ a ≤ 3 ∧ (X.1 = .S1 a ∨ X.1 = .S6 a)) :
    extIrr X X = some [(0, mk 0 0 0 0 0 0)] := by
  obtain ⟨b, t⟩ := X
  dsimp only at h
  rcases h with rfl | ⟨a, ha, hb, rfl | rfl⟩
  · simp only [extIrr, extSummands, sub_self]; decide +kernel
  all_goals
    have hcases : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases hcases with rfl | rfl | rfl <;>
      simp only [extIrr, extSummands, sub_self] <;> decide +kernel

end E6Adjoint.Combinatorics
