-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 1.00. Proposition 5.4, cubic fiber calculation and equivariant surjectivity.
module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# The Euler operator and the composition map in Proposition 5.4

The target splits into two irreducibles of dimensions 650 and 78. The source
need only be finite dimensional. Global generation lets us test the total
fiber operator on matrix units. Cubes of the six coordinate variables detect
every matrix entry, so the off-diagonal and trace tests separate the two
global projections. Irreducibility and the dimension gap finish the proof.
-/

@[expose] public section
noncomputable section

namespace E6Adjoint.Derived.EulerFiber

open Function Module MvPolynomial

universe u

section Representations

variable {k G V L S : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup L] [Module k L]
  [AddCommGroup S] [Module k S]

/-- A stable subspace is a subrepresentation, so irreducibility applies to it. -/
theorem stable_dichotomy (ρ : Representation k G L) (hirr : ρ.IsIrreducible)
    (U : Submodule k L) (stable : ∀ g, ∀ x ∈ U, ρ g x ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  let _ := hirr
  let R : Subrepresentation ρ := ⟨U, fun g x hx => stable g x hx⟩
  exact (eq_bot_or_eq_top R).imp (congrArg Subrepresentation.toSubmodule)
    (congrArg Subrepresentation.toSubmodule)

/-- If the first map has larger rank, its restriction to the kernel of the
second map cannot vanish, by rank-nullity. -/
theorem map_ker_ne_bot [Module.Finite k V] (f : V →ₗ[k] L) (g : V →ₗ[k] S)
    (dim : finrank k (LinearMap.range g) < finrank k (LinearMap.range f)) :
    (LinearMap.ker g).map f ≠ ⊥ := by
  intro h
  have hle : LinearMap.ker g ≤ LinearMap.ker f := by
    intro x hx
    have hm : f x ∈ (LinearMap.ker g).map f := ⟨x, hx, rfl⟩
    rw [h] at hm
    exact hm
  have hdim := Submodule.finrank_mono hle
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := g.finrank_range_add_finrank_ker
  omega

/-- A map to the product of two irreducibles of unequal dimensions misses
one factor entirely or hits the whole product. No decomposition of the source
or complete reducibility of the category is needed. -/
theorem equivariant_trichotomy [Module.Finite k V]
    (ρ : Representation k G V) (σ : Representation k G L) (τ : Representation k G S)
    (hσ : σ.IsIrreducible) (hτ : τ.IsIrreducible) (dim : finrank k S < finrank k L)
    (f : V →ₗ[k] L) (g : V →ₗ[k] S)
    (hf : ∀ a v, f (ρ a v) = σ a (f v)) (hg : ∀ a v, g (ρ a v) = τ a (g v)) :
    f = 0 ∨ g = 0 ∨ Surjective (f.prod g) := by
  have hL := stable_dichotomy σ hσ (LinearMap.range f) (by
    rintro a _ ⟨v, rfl⟩
    exact ⟨ρ a v, hf a v⟩)
  have hS := stable_dichotomy τ hτ (LinearMap.range g) (by
    rintro a _ ⟨v, rfl⟩
    exact ⟨ρ a v, hg a v⟩)
  rcases hL with hL | hL
  · exact Or.inl (LinearMap.range_eq_bot.mp hL)
  rcases hS with hS | hS
  · exact Or.inr (Or.inl (LinearMap.range_eq_bot.mp hS))
  have hK := stable_dichotomy σ hσ ((LinearMap.ker g).map f) (by
    rintro a _ ⟨v, hv, rfl⟩
    refine ⟨ρ a v, LinearMap.mem_ker.mpr ?_, hf a v⟩
    rw [hg, LinearMap.mem_ker.mp hv, map_zero])
  have htop := hK.resolve_left (map_ker_ne_bot f g (by rwa [hL, hS, finrank_top, finrank_top]))
  refine Or.inr (Or.inr ?_)
  rintro ⟨x, y⟩
  obtain ⟨v, hv⟩ := LinearMap.range_eq_top.mp hS y
  have hx : x - f v ∈ (LinearMap.ker g).map f := by rw [htop]; exact Submodule.mem_top
  obtain ⟨w, hw, hw'⟩ := hx
  exact ⟨w + v, Prod.ext (by simp [hw']) (by simp [LinearMap.mem_ker.mp hw, hv])⟩

end Representations

/-! ## The fiber at the basepoint, after trivializing the line twist -/

abbrev Six (k : Type*) := Fin 6 → k
abbrev Mat (k : Type*) := Matrix (Fin 6) (Fin 6) k
abbrev Cubic (k : Type*) [Field k] := ↥(homogeneousSubmodule (Fin 6) k 3)

section Cubics

variable {k : Type*} [Field k]

/-- Coordinate vectors, also used as coordinate covectors in the dual basis. -/
def basisVec (i : Fin 6) : Six k := Pi.single i 1

def cube (i : Fin 6) : Cubic k := ⟨X i ^ 3, isHomogeneous_X_pow i 3⟩

/-- The degree-one polynomial associated to a vector in the fiber. -/
def form (v : Six k) : MvPolynomial (Fin 6) k := ∑ i, C (v i) * X i

/-- The infinitesimal matrix action on cubics, with the column index
specifying which partial derivative is taken. -/
def action (M : Mat k) (p : Cubic k) : Cubic k :=
  ⟨∑ j, form (fun i => M i j) * pderiv j p.val, by
    have hp : p.val.IsHomogeneous 3 := p.property
    apply IsHomogeneous.sum
    intro j _
    have hlin : (form (fun i => M i j)).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _
    exact hlin.mul hp.pderiv⟩

/-- A rank-one matrix acts by multiplication after directional differentiation. -/
theorem action_vecMulVec (v α : Six k) (p : Cubic k) :
    (action (Matrix.vecMulVec v α) p).val =
      form v * (∑ j, C (α j) * pderiv j p.val) := by
  simp only [action, form, Matrix.vecMulVec_apply, map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The scalar direction is the Euler operator on the entire cubic fiber. -/
theorem action_one (p : Cubic k) : (action 1 p).val = 3 • p.val := by
  have hp : p.val.IsHomogeneous 3 := p.property
  simpa [action, form, Matrix.one_apply, apply_ite C, ite_mul] using
    hp.sum_X_mul_pderiv

/-- Only the `j`-th column contributes on the cube of the `j`-th variable. -/
theorem action_cube (M : Mat k) (j : Fin 6) :
    (action M (cube j)).val = form (fun i => M i j) * (3 * X j ^ 2) := by
  simp only [action, cube, pderiv_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [pderiv_X_of_ne (Ne.symm hij), mul_zero, mul_zero]
  · simp

theorem eval_form (v : Six k) (i : Fin 6) :
    MvPolynomial.eval (basisVec i) (form v) = v i := by
  simp [form, basisVec, Pi.single_apply, mul_ite]

/-- Test on six cubes, cancel the common quadratic factor and evaluate the
resulting linear forms to recover the individual matrix entries. -/
theorem action_injective [CharZero k] : Injective (action (k := k)) := by
  intro M N h
  ext i j
  have he := congrArg (fun op : Cubic k → Cubic k => (op (cube j)).val) h
  change (action M (cube j)).val = (action N (cube j)).val at he
  rw [action_cube, action_cube] at he
  have hn : (3 * X j ^ 2 : MvPolynomial (Fin 6) k) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (X_ne_zero j))
  have hcol := mul_right_cancel₀ hn he
  simpa only [eval_form] using congrArg (MvPolynomial.eval (basisVec i)) hcol

end Cubics

/-! ## Global sections and the fiber formula -/

/-- `P` and `Q` are the two spaces of sections, in order of composition.
Their basepoint values are a covector and a vector respectively. The two
global target factors evaluate to a traceless matrix and a scalar. All
coordinate choices are made after trivializing the twist at the point. -/
structure Data (k : Type u) [Field k] (P Q Y : Type*)
    [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
    [AddCommGroup Y] [Module k Y] where
  G : GrpCat.{u}
  large : Representation k G (Fin 650 → k)
  small : Representation k G (Fin 78 → k)
  large_irreducible : large.IsIrreducible
  small_irreducible : small.IsIrreducible
  split : Y ≃ₗ[k] (Fin 650 → k) × (Fin 78 → k)
  evalP : P →ₗ[k] Six k
  evalQ : Q →ₗ[k] Six k
  generatedP : Surjective evalP
  generatedQ : Surjective evalQ
  evalLarge : (Fin 650 → k) →ₗ[k] Mat k
  trace_zero : ∀ x, (evalLarge x).trace = 0
  evalSmall : (Fin 78 → k) →ₗ[k] k

namespace Data

variable {k : Type u} [Field k] {P Q Y : Type*}
  [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
  [AddCommGroup Y] [Module k Y] (D : Data k P Q Y)
  {V : Type*} [AddCommGroup V] [Module k V]

include D in
theorem finite : Module.Finite k Y := Module.Finite.equiv D.split.symm

include D in
theorem finrank : Module.finrank k Y = 728 := by
  rw [D.split.finrank_eq, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi]
  simp

/-- Transport the target action through the prescribed splitting. -/
def Equivariant (μ : V →ₗ[k] Y) : Prop :=
  ∃ ρ : Representation k D.G V, ∀ a v,
    D.split (μ (ρ a v)) = (D.large.prod D.small) a (D.split (μ v))

def matrixAt (y : Y) : Mat k :=
  D.evalLarge (D.split y).1 + D.evalSmall (D.split y).2 • (1 : Mat k)

/-- The fiberwise composition law for the **total** product on each cubic.
It is independent of the map through which the products will be realized. -/
def FiberFormula (compose : P → Q → Y) : Prop :=
  ∀ p q (f : Cubic k), (action (D.matrixAt (compose p q)) f).val =
    form (D.evalQ q) * (∑ j, C (D.evalP p j) * pderiv j f.val)

variable [CharZero k]

/-- Global generation lifts each rank-one matrix to a product, as detected
by the action on cubics. -/
theorem rankOne (compose : P → Q → Y) (h : D.FiberFormula compose) (v α : Six k) :
    ∃ p q, D.matrixAt (compose p q) = Matrix.vecMulVec v α := by
  obtain ⟨p, rfl⟩ := D.generatedP α
  obtain ⟨q, rfl⟩ := D.generatedQ v
  refine ⟨p, q, action_injective (funext fun f => Subtype.ext ?_)⟩
  rw [h p q f, action_vecMulVec]

/-- An off-diagonal matrix unit cannot come from the scalar factor. -/
theorem large_witness (compose : P → Q → Y) (h : D.FiberFormula compose) :
    ∃ p q, (D.split (compose p q)).1 ≠ 0 := by
  obtain ⟨p, q, hpq⟩ := D.rankOne compose h (basisVec 1) (basisVec 0)
  refine ⟨p, q, fun hz => ?_⟩
  have he := congrArg (fun M : Mat k => M 1 0) hpq
  simp [matrixAt, hz, Matrix.vecMulVec_apply, basisVec] at he

/-- A diagonal matrix unit has trace one, so the scalar factor contributes. -/
theorem small_witness (compose : P → Q → Y) (h : D.FiberFormula compose) :
    ∃ p q, (D.split (compose p q)).2 ≠ 0 := by
  obtain ⟨p, q, hpq⟩ := D.rankOne compose h (basisVec 0) (basisVec 0)
  refine ⟨p, q, fun hz => ?_⟩
  have he := congrArg Matrix.trace hpq
  simp [matrixAt, hz, D.trace_zero, basisVec] at he

/-- Proposition 5.4. For postcomposition by the evaluation arrow, `realizes`
comes from factoring products through its source. -/
theorem surjective [Module.Finite k V] (μ : V →ₗ[k] Y) (compose : P → Q → Y)
    (equivariant : D.Equivariant μ) (realizes : ∀ p q, ∃ v, μ v = compose p q)
    (formula : D.FiberFormula compose) : Surjective μ := by
  obtain ⟨ρ, hρ⟩ := equivariant
  let f := (LinearMap.fst k _ _).comp (D.split.toLinearMap.comp μ)
  let g := (LinearMap.snd k _ _).comp (D.split.toLinearMap.comp μ)
  have hs := equivariant_trichotomy ρ D.large D.small
    D.large_irreducible D.small_irreducible (by simp) f g
    (fun a v => congrArg Prod.fst (hρ a v)) (fun a v => congrArg Prod.snd (hρ a v))
  rcases hs with hf | hg | onto
  · obtain ⟨p, q, hpq⟩ := D.large_witness compose formula
    obtain ⟨v, hv⟩ := realizes p q
    rw [← hv] at hpq
    exact (hpq (show f v = 0 by rw [hf]; rfl)).elim
  · obtain ⟨p, q, hpq⟩ := D.small_witness compose formula
    obtain ⟨v, hv⟩ := realizes p q
    rw [← hv] at hpq
    exact (hpq (show g v = 0 by rw [hg]; rfl)).elim
  · intro y
    obtain ⟨v, hv⟩ := onto (D.split y)
    exact ⟨v, D.split.injective hv⟩

theorem finrank_ker [Module.Finite k V] (μ : V →ₗ[k] Y) (compose : P → Q → Y)
    (equivariant : D.Equivariant μ) (realizes : ∀ p q, ∃ v, μ v = compose p q)
    (formula : D.FiberFormula compose) (dim : Module.finrank k V = 729) :
    Module.finrank k (LinearMap.ker μ) = 1 := by
  have h := μ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (D.surjective μ compose equivariant realizes formula),
    finrank_top, D.finrank, dim] at h
  omega

end Data

/-- Concrete tests in characteristic zero. The root operator and the Euler
operator send the same cubic to different nonzero cubics. -/
theorem cubic_sanity :
    let root : Mat ℚ := Matrix.vecMulVec (basisVec 1) (basisVec 0)
    let p : Cubic ℚ := cube 0
    (action root p).val = 3 * X 1 * X 0 ^ 2 ∧
    (action 1 p).val = 3 * X 0 ^ 3 ∧
    action root p ≠ 0 ∧ action 1 p ≠ 0 ∧ action root p ≠ action 1 p := by
  intro root p
  have hr : (action root p).val = 3 * X 1 * X 0 ^ 2 := by
    simp [p, root, action_cube, form, Matrix.vecMulVec_apply, basisVec, Pi.single_apply,
      apply_ite C, ite_mul]
    ring
  have he : (action 1 p).val = 3 * X 0 ^ 3 := by
    rw [action_one, nsmul_eq_mul]
    simp [p, cube]
  refine ⟨hr, he, ?_, ?_, ?_⟩
  · intro h
    rw [h] at hr
    have hz := congrArg (MvPolynomial.eval (fun _ => (1 : ℚ))) hr
    norm_num at hz
  · intro h
    rw [h] at he
    have hz := congrArg (MvPolynomial.eval (fun _ => (1 : ℚ))) he
    norm_num at hz
  · intro h
    rw [h, he] at hr
    have hz := congrArg (MvPolynomial.eval (basisVec 0)) hr
    norm_num [basisVec, Pi.single_apply] at hz

namespace Sanity

/-- For testing, a representation containing all linear automorphisms is
irreducible. Extend a linear equivalence between two lines. -/
theorem irreducible {k G L : Type*} [Field k] [Group G]
    [AddCommGroup L] [Module k L] [Nontrivial L] (ρ : Representation k G L)
    (all : ∀ e : L ≃ₗ[k] L, ∃ a, ρ a = e.toLinearMap) : ρ.IsIrreducible := by
  have : Nontrivial (Subrepresentation ρ) :=
    ⟨⊥, ⊤, fun h => bot_ne_top (α := Submodule k L) (congrArg Subrepresentation.toSubmodule h)⟩
  apply IsSimpleOrder.of_forall_eq_top
  intro U hU
  have hne : U.toSubmodule ≠ ⊥ := fun h => hU (Subrepresentation.toSubmodule_injective h)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  apply Subrepresentation.toSubmodule_injective
  change U.toSubmodule = ⊤
  apply top_unique
  intro y _
  by_cases hy : y = 0
  · exact hy.symm ▸ U.toSubmodule.zero_mem
  let ex := LinearEquiv.toSpanNonzeroSingleton k L x hx0
  let ey := LinearEquiv.toSpanNonzeroSingleton k L y hy
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq (ex.symm.trans ey)
  have hxy : y = e x := by
    have h := he (ex 1)
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h
    simpa [ex, ey] using h
  obtain ⟨a, ha⟩ := all e
  rw [hxy, ← LinearEquiv.coe_toLinearMap, ← ha]
  exact U.apply_mem_toSubmodule a hx

abbrev Large := Fin 650 → ℚ
abbrev Small := Fin 78 → ℚ
abbrev Sections := Six ℚ × (Fin 21 → ℚ)

/-- A test with the dimensions of Proposition 5.4. Use the two standard
representations of GL(650) × GL(78) and an extra trivial source line.
This checks consistency of the linear hypotheses independently of geometry. -/
theorem global_sanity :
    let μ := LinearMap.fst ℚ (Large × Small) ℚ
    ∃ (D : Data ℚ Sections Sections (Large × Small)) (compose : Sections → Sections → Large × Small),
      D.Equivariant μ ∧ (∀ p q, ∃ v, μ v = compose p q) ∧ D.FiberFormula compose ∧
      Surjective μ ∧ finrank ℚ (LinearMap.ker μ) = 1 := by
  intro μ
  let G := GrpCat.of ((Large ≃ₗ[ℚ] Large) × (Small ≃ₗ[ℚ] Small))
  let σ : Representation ℚ G Large := ⟨⟨fun a => a.1.toLinearMap, rfl⟩, fun _ _ => rfl⟩
  let τ : Representation ℚ G Small := ⟨⟨fun a => a.2.toLinearMap, rfl⟩, fun _ _ => rfl⟩
  let e := LinearEquiv.ofFinrankEq (R := ℚ) Large (Mat ℚ × (Fin 614 → ℚ))
    (by simp [Large, Mat, Module.finrank_matrix])
  let traceless : Mat ℚ →ₗ[ℚ] Mat ℚ :=
    { toFun := fun M => M - (M.trace / 6) • (1 : Mat ℚ)
      map_add' := by
        intro M N
        simp only [Matrix.trace_add, add_div, add_smul]
        abel
      map_smul' := by
        intro c M
        simp [smul_sub, smul_smul, mul_div_assoc] }
  let D : Data ℚ Sections Sections (Large × Small) :=
    { G := G
      large := σ
      small := τ
      large_irreducible := irreducible σ fun e => ⟨(e, 1), rfl⟩
      small_irreducible := irreducible τ fun e => ⟨(1, e), rfl⟩
      split := LinearEquiv.refl ℚ _
      evalP := LinearMap.fst ℚ _ _
      evalQ := LinearMap.fst ℚ _ _
      generatedP := fun x => ⟨(x, 0), rfl⟩
      generatedQ := fun x => ⟨(x, 0), rfl⟩
      evalLarge := traceless.comp ((LinearMap.fst ℚ _ _).comp e.toLinearMap)
      trace_zero := by
        intro x
        simp [traceless]
      evalSmall := LinearMap.proj 0 }
  let compose := fun p q : Sections =>
    let M := Matrix.vecMulVec q.1 p.1
    (e.symm (M, 0), fun _ : Fin 78 => M.trace / 6)
  have he : D.Equivariant μ :=
    ⟨(σ.prod τ).prod (Representation.trivial ℚ G ℚ), fun _ _ => rfl⟩
  have hr : ∀ p q, ∃ v, μ v = compose p q := fun p q => ⟨(compose p q, 0), rfl⟩
  have hf : D.FiberFormula compose := by
    intro p q f
    have h : D.matrixAt (compose p q) = Matrix.vecMulVec q.1 p.1 := by
      simp [Data.matrixAt, D, compose, traceless]
    rw [h, action_vecMulVec]
    rfl
  exact ⟨D, compose, he, hr, hf, D.surjective μ compose he hr hf,
    D.finrank_ker μ compose he hr hf (by simp [Large, Small])⟩

end Sanity

end E6Adjoint.Derived.EulerFiber
