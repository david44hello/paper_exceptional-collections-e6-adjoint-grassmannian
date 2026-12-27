-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-!
# Balancing the two components of the adjoint monad

The intended line is the space of equivariant maps. The proof uses
only a one-dimensional subspace containing both composites. In particular no dimension bound on
the latter is needed. The chosen coefficient is nonzero, so the rescaling
of the dual evaluation remains a monomorphism.
-/

open CategoryTheory CategoryTheory.Limits
noncomputable section

namespace E6Adjoint.AdjointMonad

variable {k : Type*} [Field k]

theorem balance {V : Type*} [AddCommGroup V] [Module k V] (U : Submodule k V)
    (h : Module.finrank k U = 1) {x y : V} (hx : x ∈ U) (hy : y ∈ U)
    (nx : x ≠ 0) (ny : y ≠ 0) : ∃! c : k, c ≠ 0 ∧ x + c • y = 0 := by
  let y' : U := ⟨y, hy⟩
  have hy' : y' ≠ 0 := fun h0 => ny (congrArg Subtype.val h0)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' y' hy').mp h ⟨-x, U.neg_mem hx⟩
  have eq : c • y = -x := congrArg Subtype.val hc
  have nc : c ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at eq
    exact nx (neg_eq_zero.mp eq.symm)
  refine ⟨c, ⟨nc, by rw [eq, add_neg_cancel]⟩, ?_⟩
  rintro b ⟨_, hb⟩
  exact smul_left_injective k ny (by change b • y = c • y; rw [eq]; exact eq_neg_of_add_eq_zero_right hb)

/-- The sign is fixed by the requirement that the composite vanish. -/
example : ∃! c : ℚ, c ≠ 0 ∧ (2 : ℚ) + c • (3 : ℚ) = 0 :=
  balance (⊤ : Submodule ℚ ℚ) (by simp) (Submodule.mem_top) (Submodule.mem_top)
    (by norm_num) (by norm_num)

variable {C : Type*} [Category C] [Abelian C] [Linear k C]

/-- Here A is the twisted dual of B, U is the adjoint representation tensored
with the structure sheaf O, and H is the trace-free middle bundle.
The last input identifies the middle cohomology from the Levi grading
whenever the dual components have been balanced. -/
def Evaluation (k : Type*) [Field k] [Linear k C] (A U O B H : C) : Prop :=
  ∃ (α : U ⟶ B) (β : O ⟶ B) (a : A ⟶ U) (b : A ⟶ O),
    Epi (biprod.desc α β) ∧ Mono (biprod.lift a b) ∧
    (∃ R : Submodule k (A ⟶ B), Module.finrank k R = 1 ∧
      a ≫ α ∈ R ∧ b ≫ β ∈ R ∧ a ≫ α ≠ 0 ∧ b ≫ β ≠ 0) ∧
    ∀ c : k, c ≠ 0 → ∀ hz : biprod.lift a (c • b) ≫ biprod.desc α β = 0,
      Nonempty (cokernel (kernel.lift _ _ hz) ≅ H)

/-- Rescale only the second component of the dual map. -/
theorem rescale_mono {A U O : C} (a : A ⟶ U) (b : A ⟶ O)
    [Mono (biprod.lift a b)] {c : k} (hc : c ≠ 0) : Mono (biprod.lift a (c • b)) := by
  constructor
  intro X u v eq
  apply (cancel_mono (biprod.lift a b)).mp
  apply biprod.hom_ext
  · simpa only [Category.assoc, biprod.lift_fst] using congrArg (· ≫ biprod.fst) eq
  · have hs := congrArg (· ≫ biprod.snd) eq
    simp only [Category.assoc, biprod.lift_snd, Linear.comp_smul] at hs
    simp only [Category.assoc, biprod.lift_snd]
    exact smul_right_injective _ hc hs

/-- The kernel of evaluation and the two short exact sequences of Proposition 2.1. -/
theorem two_sequences {A U O B H : C} (h : Evaluation k A U O B H) :
    ∃ (Z : C) (m : Z ⟶ U ⊞ O) (p : U ⊞ O ⟶ B) (i : A ⟶ Z) (q : Z ⟶ H)
      (h₁ : m ≫ p = 0) (h₂ : i ≫ q = 0),
      (ShortComplex.mk m p h₁).ShortExact ∧ (ShortComplex.mk i q h₂).ShortExact := by
  obtain ⟨α, β, a, b, hp, hi, ⟨R, hd, hx, hy, nx, ny⟩, hH⟩ := h
  obtain ⟨c, ⟨hc, he⟩, _⟩ := balance R hd hx hy nx ny
  let p := biprod.desc α β
  let u := biprod.lift a (c • b)
  have hu : u ≫ p = 0 := by
    unfold u p
    rw [biprod.lift_desc, Linear.smul_comp]
    exact he
  have : Mono u := rescale_mono a b hc
  let i := kernel.lift p u hu
  have : Mono i := mono_of_mono_fac (kernel.lift_ι p u hu)
  obtain ⟨e⟩ := hH c hc hu
  let q := cokernel.π i ≫ e.hom
  have hq : i ≫ q = 0 := by simp [q]
  refine ⟨kernel p, kernel.ι p, p, i, q, kernel.condition p, hq,
    { exact := ShortComplex.exact_kernel p }, ?_⟩
  have hIso : ShortComplex.mk i (cokernel.π i) (cokernel.condition i) ≅
      ShortComplex.mk i q hq :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e (by simp) (by simp [q])
  exact { exact := ShortComplex.exact_of_iso hIso (ShortComplex.exact_cokernel i) }

end E6Adjoint.AdjointMonad
