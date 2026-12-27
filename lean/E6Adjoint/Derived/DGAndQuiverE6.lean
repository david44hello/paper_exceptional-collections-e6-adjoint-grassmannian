-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic
public import E6Adjoint.Foundations.TriangulatedSOD

@[expose] public section

/-!
# the paper Derived Foundation: Bipartite `E₆` Quiver, Path Algebra `k Q_{E_6}`,
# `D^b(E₆)`, `D^b(A₂)`, DG-Algebras, DG-Categories, Homotopy Category `H^0(𝒜)`,
# DG-Enhancements, and Two-Sided Tilting Bimodule Complexes

Pure-Mathlib `v4.37.1` formalization of the derived quiver foundation (§5.3–5.4,
[Bon89, BK90, Kel94, Yek99, RZ03]):

1. **Bipartite `E₆` Dynkin quiver `E6Bipartite` and `A₂` quiver `A2Quiver` (Theorem 5.6):**
   - Exact 5 arrows matching Theorem 5.6:
     `T₂ ← T₁ → T₅ ← T₄ → T₆` and `T₃ → T₅`
     (`a12 : 0 → 1`, `a15 : 0 → 4`, `a35 : 2 → 4`, `a45 : 3 → 4`, `a46 : 3 → 5`).
   - Proved bipartite (`e6Bipartite_no_length2_path`: zero composable arrow pairs).
2. **General Path Algebra `PathAlgebra k V` for any finite quiver (`[Fintype V] [DecidableEq V]`):**
   - Genuine `Ring (PathAlgebra k V)` and `Algebra k (PathAlgebra k V)` in the exact
     right-module / composition-order convention of Theorem 5.6 (`e_b * α * e_a = α` for
     `α : a → b`), proved from `Quiver.Path.comp_assoc`.
   - **Concrete compiled theorems:**
     - `e6PathAlgebra_finrank : Module.finrank ℚ (PathAlgebra ℚ E6Bipartite) = 11`,
     - `a2PathAlgebra_finrank : Module.finrank ℚ (PathAlgebra ℚ A2Quiver) = 3`,
     - `vertexIdem_mul_arrow_mul_vertexIdem` (`e_b * α * e_a = α`).
3. **Bounded derived category of finite-dimensional quiver representations `DbQuiver k V`:**
   - `DbE6 k := DbQuiver k E6Bipartite` and `DbA2 k := DbQuiver k A2Quiver`, sitting inside
     Mathlib's `DerivedCategory (ModuleCat (PathAlgebra k V))`, with concrete compiled object
     `regularModule_in_DbE6` (`(ℚ Q_{E_6})[0] ∈ DbE6 ℚ`).
4. **DG-Algebras (`DGAlgebra k`), DG-Categories (`DGCategory k`), Homotopy Category `H0Cat 𝒜`,
   DG-Enhancement (`DGEnhancement k C`), and Two-Sided Bimodule Complexes (`BimoduleDerived k A`):**
   - Genuine graded Leibniz rule, `d² = 0`, proved `Category (H0Obj 𝒜)` on `Z⁰ / B⁰`,
   - Concrete compiled examples: `e6PathFormalDGA` (`ℚ Q_{E_6}` as formal DGA) and
     `e6PathDGCategory` (1-object DG-category over `ℚ Q_{E_6}`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Quiver TensorProduct
open scoped ZeroObject

namespace E6Adjoint.Derived

universe u v w

/-! ### 0. Derived-Category Helper: Homology of `singleFunctor C 0` vanishes in degree `i ≠ 0` -/

/-- For any abelian category `C`, any `M : C`, and any `i ≠ 0`, the `i`-th homology of
`(DerivedCategory.singleFunctor C 0).obj M` is zero. -/
theorem isZero_homologyFunctor_singleFunctor {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] (M : C) (i : ℤ) (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor C i).obj ((DerivedCategory.singleFunctor C 0).obj M)) := by
  let K := (CochainComplex.singleFunctor C 0).obj M
  have hX : IsZero (K.X i) := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi
  have hH_K : IsZero (K.homology i) := by
    let sc := K.sc i
    have hX2 : IsZero sc.X₂ := hX
    have hcyc : IsZero sc.cycles := by
      rw [IsZero.iff_id_eq_zero]
      apply (cancel_mono sc.iCycles).mp
      rw [zero_comp]
      exact hX2.eq_of_tgt _ _
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_epi sc.homologyπ).mp
    rw [comp_zero]
    exact hcyc.eq_of_src _ _
  have hiso : (DerivedCategory.homologyFunctor C i).obj ((DerivedCategory.singleFunctor C 0).obj M) ≅
      K.homology i :=
    (DerivedCategory.homologyFunctor C i).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ C 0).app M) ≪≫
      (DerivedCategory.homologyFunctorFactors C i).app K
  exact hH_K.of_iso hiso

/-! ### 1. Bipartite `E₆` Quiver (Theorem 5.6) and `A₂` Quiver (Proposition 5.4) -/

/-- Vertex type of the bipartite `E₆` quiver (`0..5` corresponding to `T₁..T₆` in Theorem 5.6). -/
abbrev E6Bipartite := Fin 6

/-- Arrows of the bipartite `E₆` Dynkin quiver of Theorem 5.6:
`T₂ ← T₁ → T₅ ← T₄ → T₆` and `T₃ → T₅`
(sources `{0, 2, 3} = {T₁, T₃, T₄}`, sinks `{1, 4, 5} = {T₂, T₅, T₆}`). -/
inductive E6Arrow : E6Bipartite → E6Bipartite → Type
  | a12 : E6Arrow 0 1
  | a15 : E6Arrow 0 4
  | a35 : E6Arrow 2 4
  | a45 : E6Arrow 3 4
  | a46 : E6Arrow 3 5
  deriving DecidableEq

instance : Quiver E6Bipartite where
  Hom := E6Arrow

/-- **Proved bipartiteness:** no two arrows of `E6Bipartite` compose (zero length-2 paths). -/
theorem e6Bipartite_no_length2_path {u v w : E6Bipartite}
    (f : u ⟶ v) (g : v ⟶ w) : False := by
  cases f <;> cases g

/-- Vertex type of the `A₂` quiver (`0 → 1`, Proposition 5.4). -/
abbrev A2Quiver := Fin 2

inductive A2Arrow : A2Quiver → A2Quiver → Type
  | a01 : A2Arrow 0 1
  deriving DecidableEq

instance : Quiver A2Quiver where
  Hom := A2Arrow

theorem a2Quiver_no_length2_path {u v w : A2Quiver}
    (f : u ⟶ v) (g : v ⟶ w) : False := by
  cases f; cases g

/-! ### 2. General Path Algebra `PathAlgebra k V` (Right-Module / Composition-Order Convention) -/

/-- Basis of paths `(u, v, p : Path u v)` in any quiver `V`. -/
abbrev PathBasis (V : Type v) [Quiver.{w} V] := Σ u v : V, Quiver.Path u v

/-- Underlying additive group of the path algebra `k Q`: finitely supported functions
`PathBasis V →₀ k`. -/
def PathAlgebra (k : Type u) [CommRing k] (V : Type v) [Quiver.{w} V] :=
  PathBasis V →₀ k

namespace PathAlgebra

variable {k : Type u} [CommRing k] {V : Type v} [Quiver.{w} V]

instance : AddCommGroup (PathAlgebra k V) :=
  inferInstanceAs (AddCommGroup (PathBasis V →₀ k))

instance : Module k (PathAlgebra k V) :=
  inferInstanceAs (Module k (PathBasis V →₀ k))

/-- Single basis element `c · b` in `PathAlgebra k V`. -/
def single (b : PathBasis V) (c : k) : PathAlgebra k V :=
  Finsupp.single b c

lemma single_zero (b : PathBasis V) : single (k := k) b 0 = 0 := Finsupp.single_zero b

lemma single_add (b : PathBasis V) (c₁ c₂ : k) :
    single (k := k) b (c₁ + c₂) = single b c₁ + single b c₂ := Finsupp.single_add b c₁ c₂

lemma smul_single (r : k) (b : PathBasis V) (c : k) :
    r • single (k := k) b c = single b (r * c) := Finsupp.smul_single r b c

/-- Basis element `ofPath p` corresponding to a path `p : u ⟶* v`. -/
def ofPath {u v : V} (p : Quiver.Path u v) (c : k := 1) : PathAlgebra k V :=
  single (⟨u, v, p⟩ : PathBasis V) c

/-- Vertex idempotent `e_v := ofPath (Path.nil : Path v v) 1`. -/
def vertexIdem (v : V) : PathAlgebra k V :=
  ofPath (Quiver.Path.nil : Quiver.Path v v) 1

/-- Arrow element `ofArrow α := ofPath α.toPath 1`. -/
def ofArrow {u v : V} (α : u ⟶ v) : PathAlgebra k V :=
  ofPath α.toPath 1

/-- Composition-order multiplication of two basis paths:
`(u₂, v₂, q) * (u₁, v₁, p) = (u₁, v₂, p.comp q)` if `v₁ = u₂`, else `0`.
In this right-module convention (Theorem 5.6 of the paper), `e_b * α * e_a = α` for `α : a → b`. -/
def mulBasis [DecidableEq V] (b₂ b₁ : PathBasis V) (c₂ c₁ : k) : PathAlgebra k V :=
  if h : b₁.2.1 = b₂.1 then
    single (⟨b₁.1, b₂.2.1,
      b₁.2.2.comp (cast (congrArg (fun x => Quiver.Path x b₂.2.1) h.symm) b₂.2.2)⟩ : PathBasis V)
      (c₂ * c₁)
  else 0

lemma mulBasis_zero_left [DecidableEq V] (b₂ b₁ : PathBasis V) (c₁ : k) :
    mulBasis b₂ b₁ (0 : k) c₁ = 0 := by
  unfold mulBasis; split_ifs <;> simp [single_zero]

lemma mulBasis_zero_right [DecidableEq V] (b₂ b₁ : PathBasis V) (c₂ : k) :
    mulBasis b₂ b₁ c₂ (0 : k) = 0 := by
  unfold mulBasis; split_ifs <;> simp [single_zero]

lemma mulBasis_add_left [DecidableEq V] (b₂ b₁ : PathBasis V) (c c' c₁ : k) :
    mulBasis b₂ b₁ (c + c') c₁ = mulBasis b₂ b₁ c c₁ + mulBasis b₂ b₁ c' c₁ := by
  unfold mulBasis; split_ifs
  · rw [add_mul, single_add]
  · simp

lemma mulBasis_add_right [DecidableEq V] (b₂ b₁ : PathBasis V) (c₂ c c' : k) :
    mulBasis b₂ b₁ c₂ (c + c') = mulBasis b₂ b₁ c₂ c + mulBasis b₂ b₁ c₂ c' := by
  unfold mulBasis; split_ifs
  · rw [mul_add, single_add]
  · simp

/-- Multiplication on `PathAlgebra k V` extended bilinearly from `mulBasis`. -/
def mul [DecidableEq V] (x y : PathAlgebra k V) : PathAlgebra k V :=
  Finsupp.sum x fun b₂ c₂ => Finsupp.sum y fun b₁ c₁ => mulBasis b₂ b₁ c₂ c₁

instance [DecidableEq V] : Mul (PathAlgebra k V) := ⟨mul⟩

lemma single_mul_single [DecidableEq V] (b₂ b₁ : PathBasis V) (c₂ c₁ : k) :
    single b₂ c₂ * single b₁ c₁ = mulBasis b₂ b₁ c₂ c₁ := by
  change Finsupp.sum (Finsupp.single b₂ c₂)
      (fun b₂' c₂' => Finsupp.sum (Finsupp.single b₁ c₁) (fun b₁' c₁' => mulBasis b₂' b₁' c₂' c₁')) = _
  rw [Finsupp.sum_single_index]
  · exact Finsupp.sum_single_index (mulBasis_zero_right b₂ b₁ c₂)
  · exact Finset.sum_eq_zero fun b₁' _ => mulBasis_zero_left b₂ b₁' _

lemma mul_add' [DecidableEq V] (x y z : PathAlgebra k V) :
    x * (y + z) = x * y + x * z := by
  let x' : PathBasis V →₀ k := x
  let y' : PathBasis V →₀ k := y
  let z' : PathBasis V →₀ k := z
  change Finsupp.sum x' (fun b₂ c₂ => Finsupp.sum (y' + z') (fun b₁ c₁ => mulBasis b₂ b₁ c₂ c₁)) =
    Finsupp.sum x' (fun b₂ c₂ => Finsupp.sum y' (fun b₁ c₁ => mulBasis b₂ b₁ c₂ c₁)) +
    Finsupp.sum x' (fun b₂ c₂ => Finsupp.sum z' (fun b₁ c₁ => mulBasis b₂ b₁ c₂ c₁))
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun b₂ _ => ?_
  exact Finsupp.sum_add_index' (fun b₁ => mulBasis_zero_right b₂ b₁ _)
    (fun b₁ c c' => mulBasis_add_right b₂ b₁ _ c c')

lemma add_mul' [DecidableEq V] (x y z : PathAlgebra k V) :
    (x + y) * z = x * z + y * z := by
  let x' : PathBasis V →₀ k := x
  let y' : PathBasis V →₀ k := y
  let z' : PathBasis V →₀ k := z
  change Finsupp.sum (x' + y') (fun b₂ c₂ => Finsupp.sum z' (fun b₁ c₁ => mulBasis b₂ b₁ c₂ c₁)) =
    Finsupp.sum x' (fun b₂ c₂ => Finsupp.sum z' (fun b₁ c₁ => mulBasis b₂ b₁ c₂ c₁)) +
    Finsupp.sum y' (fun b₂ c₂ => Finsupp.sum z' (fun b₁ c₁ => mulBasis b₂ b₁ c₂ c₁))
  rw [Finsupp.sum_add_index']
  · intro b₂; exact Finset.sum_eq_zero fun b₁ _ => mulBasis_zero_left b₂ b₁ _
  · intro b₂ c c'
    rw [← Finsupp.sum_add]
    exact Finsupp.sum_congr fun b₁ _ => mulBasis_add_left b₂ b₁ c c' _

lemma zero_mul' [DecidableEq V] (x : PathAlgebra k V) : (0 : PathAlgebra k V) * x = 0 := by
  change Finsupp.sum (0 : PathBasis V →₀ k)
      (fun b₂ c₂ => Finsupp.sum x (fun b₁ c₁ => mulBasis b₂ b₁ c₂ c₁)) = 0
  exact Finsupp.sum_zero_index

lemma mul_zero' [DecidableEq V] (x : PathAlgebra k V) : x * (0 : PathAlgebra k V) = 0 := by
  change Finsupp.sum x (fun b₂ c₂ => Finsupp.sum (0 : PathBasis V →₀ k) (fun b₁ c₁ => mulBasis b₂ b₁ c₂ c₁)) = 0
  exact Finset.sum_eq_zero fun _ _ => Finsupp.sum_zero_index

lemma mul_assoc_basis [DecidableEq V] (b₃ b₂ b₁ : PathBasis V) (c₃ c₂ c₁ : k) :
    (single b₃ c₃ * single b₂ c₂) * single b₁ c₁ =
      single b₃ c₃ * (single b₂ c₂ * single b₁ c₁) := by
  rcases b₃ with ⟨u₃, v₃, p₃⟩
  rcases b₂ with ⟨u₂, v₂, p₂⟩
  rcases b₁ with ⟨u₁, v₁, p₁⟩
  rw [single_mul_single, single_mul_single]
  unfold mulBasis
  by_cases h23 : v₂ = u₃
  · subst h23
    by_cases h12 : v₁ = u₂
    · subst h12
      simp only [dite_eq_left_iff, single_mul_single, mulBasis, cast_eq, mul_assoc,
        Quiver.Path.comp_assoc, dite_true]
    · simp only [dite_true, dif_neg h12, single_mul_single, mulBasis, cast_eq, mul_zero']
  · by_cases h12 : v₁ = u₂
    · subst h12
      simp only [dif_neg h23, dite_true, zero_mul', single_mul_single, mulBasis, cast_eq]
    · simp only [dif_neg h23, dif_neg h12, zero_mul', mul_zero']

private lemma induction_linear {P : PathAlgebra k V → Prop}
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsingle : ∀ b c, P (single b c)) (x : PathAlgebra k V) : P x :=
  Finsupp.induction_linear x h0 hadd hsingle

lemma mul_assoc' [DecidableEq V] (x y z : PathAlgebra k V) : (x * y) * z = x * (y * z) := by
  induction x using induction_linear with
  | h0 => simp [zero_mul']
  | hadd a b ha hb => simp [add_mul', ha, hb]
  | hsingle b₃ c₃ =>
    induction y using induction_linear with
    | h0 => simp [zero_mul', mul_zero']
    | hadd a b ha hb => simp [mul_add', add_mul', ha, hb]
    | hsingle b₂ c₂ =>
      induction z using induction_linear with
      | h0 => simp [mul_zero']
      | hadd a b ha hb => simp [mul_add', ha, hb]
      | hsingle b₁ c₁ => exact mul_assoc_basis b₃ b₂ b₁ c₃ c₂ c₁

/-- Multiplicative identity `1 = ∑_{v : V} e_v` when `V` is finite. -/
def one [Fintype V] : PathAlgebra k V :=
  ∑ v : V, vertexIdem v

instance [Fintype V] : One (PathAlgebra k V) := ⟨one⟩

lemma one_mul_single [Fintype V] [DecidableEq V] (b : PathBasis V) (c : k) :
    (1 : PathAlgebra k V) * single b c = single b c := by
  rcases b with ⟨u, v, p⟩
  change (∑ w : V, single (⟨w, w, Quiver.Path.nil⟩ : PathBasis V) (1 : k)) *
      single (⟨u, v, p⟩ : PathBasis V) c = _
  have hsum : ∀ (s : Finset V),
      (∑ w ∈ s, single (⟨w, w, Quiver.Path.nil⟩ : PathBasis V) (1 : k)) *
        single (⟨u, v, p⟩ : PathBasis V) c =
      ∑ w ∈ s, single (⟨w, w, Quiver.Path.nil⟩ : PathBasis V) (1 : k) *
        single (⟨u, v, p⟩ : PathBasis V) c := by
    intro s; induction s using Finset.cons_induction with
    | empty => simp [zero_mul']
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, add_mul', ih]
  rw [hsum, Finset.sum_eq_single v]
  · rw [single_mul_single]; simp [mulBasis, cast_eq, Quiver.Path.comp_nil]
  · intro w _ hwv
    rw [single_mul_single]; unfold mulBasis; simp [hwv.symm]
  · intro hv; exact absurd (Finset.mem_univ v) hv

lemma mul_one_single [Fintype V] [DecidableEq V] (b : PathBasis V) (c : k) :
    single b c * (1 : PathAlgebra k V) = single b c := by
  rcases b with ⟨u, v, p⟩
  change single (⟨u, v, p⟩ : PathBasis V) c *
      (∑ w : V, single (⟨w, w, Quiver.Path.nil⟩ : PathBasis V) (1 : k)) = _
  have hsum : ∀ (s : Finset V),
      single (⟨u, v, p⟩ : PathBasis V) c *
        (∑ w ∈ s, single (⟨w, w, Quiver.Path.nil⟩ : PathBasis V) (1 : k)) =
      ∑ w ∈ s, single (⟨u, v, p⟩ : PathBasis V) c *
        single (⟨w, w, Quiver.Path.nil⟩ : PathBasis V) (1 : k) := by
    intro s; induction s using Finset.cons_induction with
    | empty => simp [mul_zero']
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, mul_add', ih]
  rw [hsum, Finset.sum_eq_single u]
  · rw [single_mul_single]; simp [mulBasis, cast_eq, Quiver.Path.nil_comp]
  · intro w _ hwu
    rw [single_mul_single]; unfold mulBasis; simp [hwu]
  · intro hu; exact absurd (Finset.mem_univ u) hu

/-- Genuine associative unital `Ring` instance on `PathAlgebra k V` for any finite quiver `V`. -/
instance [Fintype V] [DecidableEq V] : Ring (PathAlgebra k V) where
  mul := (· * ·)
  left_distrib := mul_add'
  right_distrib := add_mul'
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  mul_assoc := mul_assoc'
  one := 1
  one_mul x := by
    induction x using induction_linear with
    | h0 => exact mul_zero' 1
    | hadd a b ha hb => rw [mul_add', ha, hb]
    | hsingle b c => exact one_mul_single b c
  mul_one x := by
    induction x using induction_linear with
    | h0 => exact zero_mul' 1
    | hadd a b ha hb => rw [add_mul', ha, hb]
    | hsingle b c => exact mul_one_single b c

lemma smul_mul_assoc' [Fintype V] [DecidableEq V] (r : k) (x y : PathAlgebra k V) :
    (r • x) * y = r • (x * y) := by
  induction x using induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [smul_add, add_mul, ha, hb]
  | hsingle b₂ c₂ =>
    induction y using induction_linear with
    | h0 => simp
    | hadd a b ha hb => simp [mul_add, smul_add, ha, hb]
    | hsingle b₁ c₁ =>
      rw [smul_single, single_mul_single, single_mul_single]
      unfold mulBasis; split_ifs
      · rw [smul_single, mul_assoc]
      · simp

lemma mul_smul_comm' [Fintype V] [DecidableEq V] (r : k) (x y : PathAlgebra k V) :
    x * (r • y) = r • (x * y) := by
  induction x using induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [add_mul, smul_add, ha, hb]
  | hsingle b₂ c₂ =>
    induction y using induction_linear with
    | h0 => simp
    | hadd a b ha hb => simp [smul_add, mul_add, ha, hb]
    | hsingle b₁ c₁ =>
      rw [smul_single, single_mul_single, single_mul_single]
      unfold mulBasis; split_ifs
      · rw [smul_single]; congr 1; ring
      · simp

/-- Genuine `Algebra k (PathAlgebra k V)` instance for any finite quiver `V`. -/
instance [Fintype V] [DecidableEq V] : Algebra k (PathAlgebra k V) :=
  Algebra.ofModule smul_mul_assoc' mul_smul_comm'

/-- **Exact Theorem 5.6 right-module convention check:** `e_b * α * e_a = α` for every arrow `α : a → b`! -/
theorem vertexIdem_mul_arrow_mul_vertexIdem [Fintype V] [DecidableEq V] {a b : V} (α : a ⟶ b) :
    vertexIdem (k := k) b * ofArrow (k := k) α * vertexIdem (k := k) a = ofArrow (k := k) α := by
  unfold vertexIdem ofArrow ofPath
  rw [single_mul_single]
  simp only [mulBasis, dite_true, one_mul, cast_eq, Quiver.Path.comp_nil]
  rw [single_mul_single]
  simp only [mulBasis, dite_true, mul_one, cast_eq, Quiver.Path.nil_comp]

end PathAlgebra

/-! ### 3. Concrete Compiled Dimension Theorems for `ℚ Q_{E_6}` (dim 11) and `ℚ A₂` (dim 3) -/

/-- Explicit finite enumeration of all 11 paths of the bipartite `E₆` quiver
(6 trivial vertex paths + 5 arrows). -/
def e6PathEquiv : PathBasis E6Bipartite ≃ Fin 11 where
  toFun
    | ⟨u, _, .nil⟩ => ⟨u.1, by omega⟩
    | ⟨_, _, .cons .nil .a12⟩ => 6
    | ⟨_, _, .cons .nil .a15⟩ => 7
    | ⟨_, _, .cons .nil .a35⟩ => 8
    | ⟨_, _, .cons .nil .a45⟩ => 9
    | ⟨_, _, .cons .nil .a46⟩ => 10
    | ⟨_, _, .cons (.cons _ f) g⟩ => (e6Bipartite_no_length2_path f g).elim
  invFun
    | ⟨0, _⟩ => ⟨0, 0, .nil⟩
    | ⟨1, _⟩ => ⟨1, 1, .nil⟩
    | ⟨2, _⟩ => ⟨2, 2, .nil⟩
    | ⟨3, _⟩ => ⟨3, 3, .nil⟩
    | ⟨4, _⟩ => ⟨4, 4, .nil⟩
    | ⟨5, _⟩ => ⟨5, 5, .nil⟩
    | ⟨6, _⟩ => ⟨0, 1, .cons .nil .a12⟩
    | ⟨7, _⟩ => ⟨0, 4, .cons .nil .a15⟩
    | ⟨8, _⟩ => ⟨2, 4, .cons .nil .a35⟩
    | ⟨9, _⟩ => ⟨3, 4, .cons .nil .a45⟩
    | ⟨10, _⟩ => ⟨3, 5, .cons .nil .a46⟩
  left_inv x := by
    rcases x with ⟨u, v, p⟩
    cases p with
    | nil => fin_cases u <;> rfl
    | cons p' f =>
      cases p' with
      | nil => cases f <;> rfl
      | cons _ g => exact (e6Bipartite_no_length2_path g f).elim
  right_inv i := by fin_cases i <;> rfl

instance : Fintype (PathBasis E6Bipartite) := Fintype.ofEquiv (Fin 11) e6PathEquiv.symm

/-- **Concrete compiled verification:** `dim_ℚ (ℚ Q_{E_6}) = 11` (6 vertices + 5 arrows)! -/
theorem e6PathAlgebra_finrank : Module.finrank ℚ (PathAlgebra ℚ E6Bipartite) = 11 := by
  change Module.finrank ℚ (PathBasis E6Bipartite →₀ ℚ) = 11
  rw [Module.finrank_eq_card_basis (Finsupp.basisSingleOne : Module.Basis (PathBasis E6Bipartite) ℚ _),
    Fintype.card_congr e6PathEquiv, Fintype.card_fin]

/-- Explicit finite enumeration of all 3 paths of the `A₂` quiver (2 vertices + 1 arrow). -/
def a2PathEquiv : PathBasis A2Quiver ≃ Fin 3 where
  toFun
    | ⟨u, _, .nil⟩ => ⟨u.1, by omega⟩
    | ⟨_, _, .cons .nil .a01⟩ => 2
    | ⟨_, _, .cons (.cons _ f) g⟩ => (a2Quiver_no_length2_path f g).elim
  invFun
    | ⟨0, _⟩ => ⟨0, 0, .nil⟩
    | ⟨1, _⟩ => ⟨1, 1, .nil⟩
    | ⟨2, _⟩ => ⟨0, 1, .cons .nil .a01⟩
  left_inv x := by
    rcases x with ⟨u, v, p⟩
    cases p with
    | nil => fin_cases u <;> rfl
    | cons p' f =>
      cases p' with
      | nil => cases f; rfl
      | cons _ g => exact (a2Quiver_no_length2_path g f).elim
  right_inv i := by fin_cases i <;> rfl

instance : Fintype (PathBasis A2Quiver) := Fintype.ofEquiv (Fin 3) a2PathEquiv.symm

/-- **Concrete compiled verification:** `dim_ℚ (ℚ A₂) = 3` (2 vertices + 1 arrow)! -/
theorem a2PathAlgebra_finrank : Module.finrank ℚ (PathAlgebra ℚ A2Quiver) = 3 := by
  change Module.finrank ℚ (PathBasis A2Quiver →₀ ℚ) = 3
  rw [Module.finrank_eq_card_basis (Finsupp.basisSingleOne : Module.Basis (PathBasis A2Quiver) ℚ _),
    Fintype.card_congr a2PathEquiv, Fintype.card_fin]

/-! ### 4. Bounded Derived Category `D^b(mod-kQ)` (`DbE6 k`, `DbA2 k`) -/

/-- Object predicate cutting out `D^b(mod-A)` inside Mathlib's `DerivedCategory (ModuleCat A)`:
cohomology `H^i(K)` is finite-dimensional over `k` for every `i : ℤ` and vanishes outside
some bounded interval `[a, b]`. -/
def isBoundedFinDim (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] :
    letI := HasDerivedCategory.standard (ModuleCat.{u} A)
    ObjectProperty (DerivedCategory (ModuleCat.{u} A)) :=
  letI := HasDerivedCategory.standard (ModuleCat.{u} A)
  fun K =>
    (∀ i : ℤ,
      letI : Module k ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K) :=
        Module.compHom _ (algebraMap k A)
      Module.Finite k ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K)) ∧
    (∃ a b : ℤ, ∀ i : ℤ, i < a ∨ b < i →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K))

/-- Bounded derived category `D^b(mod-A)` of finite-dimensional `A`-modules. -/
abbrev BoundedFinDimDerived (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] :=
  letI := HasDerivedCategory.standard (ModuleCat.{u} A)
  (isBoundedFinDim k A).FullSubcategory

/-- `D^b(mod-A)` is closed under isomorphisms inside `DerivedCategory (ModuleCat A)`. -/
instance isBoundedFinDim_isClosedUnderIsomorphisms (k : Type u) [Field k] (A : Type u)
    [Ring A] [Algebra k A] :
    letI := HasDerivedCategory.standard (ModuleCat.{u} A)
    (isBoundedFinDim k A).IsClosedUnderIsomorphisms := by
  let := HasDerivedCategory.standard (ModuleCat.{u} A)
  refine ⟨fun {K L} e hK => ?_⟩
  constructor
  · intro i
    letI : Module k ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K) :=
      Module.compHom _ (algebraMap k A)
    letI : Module k ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj L) :=
      Module.compHom _ (algebraMap k A)
    have hfinK : Module.Finite k ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K) :=
      hK.1 i
    let eH := (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).mapIso e
    let eLin : ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K) ≃ₗ[k]
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj L) :=
      { toFun := eH.hom.hom
        invFun := eH.inv.hom
        left_inv := fun x => congrArg (fun φ : ModuleCat.Hom _ _ => φ.hom x) eH.hom_inv_id
        right_inv := fun x => congrArg (fun φ : ModuleCat.Hom _ _ => φ.hom x) eH.inv_hom_id
        map_add' := fun x y => eH.hom.hom.map_add x y
        map_smul' := fun r x => eH.hom.hom.map_smul (algebraMap k A r) x }
    exact Module.Finite.equiv eLin
  · obtain ⟨a, b, hab⟩ := hK.2
    exact ⟨a, b, fun i hi =>
      (hab i hi).of_iso ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).mapIso e).symm⟩

/-- `D^b(mod-A)` contains `0`. -/
instance isBoundedFinDim_containsZero (k : Type u) [Field k] (A : Type u)
    [Ring A] [Algebra k A] :
    letI := HasDerivedCategory.standard (ModuleCat.{u} A)
    (isBoundedFinDim k A).ContainsZero := by
  let := HasDerivedCategory.standard (ModuleCat.{u} A)
  refine ⟨0, isZero_zero _, ?_, ⟨0, 0, fun i _ =>
    (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map_isZero (isZero_zero _)⟩⟩
  intro i
  letI : Module k ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj 0) :=
    Module.compHom _ (algebraMap k A)
  have hz : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj 0) :=
    (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map_isZero (isZero_zero _)
  have hsub : Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj 0) :=
    ModuleCat.isZero_iff_subsingleton.mp hz
  exact ⟨⟨∅, by ext x; simp [hsub.elim x 0]⟩⟩

/-- `D^b(mod-A)` is stable under all `ℤ`-shifts. -/
instance isBoundedFinDim_isStableUnderShift (k : Type u) [Field k] (A : Type u)
    [Ring A] [Algebra k A] :
    letI := HasDerivedCategory.standard (ModuleCat.{u} A)
    (isBoundedFinDim k A).IsStableUnderShift ℤ := by
  let := HasDerivedCategory.standard (ModuleCat.{u} A)
  refine ⟨fun n => ⟨fun K hK => ?_⟩⟩
  have hIso : ∀ i : ℤ,
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj (K⟦n⟧)) ≅
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) (i + n)).obj K) := fun i =>
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).shiftIso n i (i + n) (by omega)).app K
  constructor
  · intro i
    letI : Module k ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj (K⟦n⟧)) :=
      Module.compHom _ (algebraMap k A)
    letI : Module k ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) (i + n)).obj K) :=
      Module.compHom _ (algebraMap k A)
    have hfin : Module.Finite k ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) (i + n)).obj K) :=
      hK.1 (i + n)
    let eH := (hIso i).symm
    let eLin : ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) (i + n)).obj K) ≃ₗ[k]
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj (K⟦n⟧)) :=
      { toFun := eH.hom.hom
        invFun := eH.inv.hom
        left_inv := fun x => congrArg (fun φ : ModuleCat.Hom _ _ => φ.hom x) eH.hom_inv_id
        right_inv := fun x => congrArg (fun φ : ModuleCat.Hom _ _ => φ.hom x) eH.inv_hom_id
        map_add' := fun x y => eH.hom.hom.map_add x y
        map_smul' := fun r x => eH.hom.hom.map_smul (algebraMap k A r) x }
    exact Module.Finite.equiv eLin
  · obtain ⟨a, b, hab⟩ := hK.2
    exact ⟨a - n, b - n, fun i hi => (hab (i + n) (by omega)).of_iso (hIso i)⟩

/-- `D^b(mod-A)` is closed under extensions in distinguished triangles (2-of-3 on the homology
long exact sequence in `DerivedCategory (ModuleCat A)`). -/
instance isBoundedFinDim_isTriangulatedClosed₂ (k : Type u) [Field k] (A : Type u)
    [Ring A] [Algebra k A] :
    letI := HasDerivedCategory.standard (ModuleCat.{u} A)
    (isBoundedFinDim k A).IsTriangulatedClosed₂ := by
  let := HasDerivedCategory.standard (ModuleCat.{u} A)
  refine ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ => ?_
  constructor
  · intro i
    letI : Module k ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj T.obj₁) :=
      Module.compHom _ (algebraMap k A)
    letI : Module k ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj T.obj₂) :=
      Module.compHom _ (algebraMap k A)
    letI : Module k ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj T.obj₃) :=
      Module.compHom _ (algebraMap k A)
    have hfin₁ : Module.Finite k ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj T.obj₁) := h₁.1 i
    have hfin₃ : Module.Finite k ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj T.obj₃) := h₃.1 i
    have hcomp0 : ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map T.mor₁) ≫
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map T.mor₂) = 0 := by
      rw [← Functor.map_comp, Pretriangulated.comp_distTriang_mor_zero₁₂ T hT, Functor.map_zero]
    have hex : (ShortComplex.mk
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map T.mor₁)
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map T.mor₂)
        hcomp0).Exact :=
      DerivedCategory.HomologySequence.exact₂ T hT i
    have hex_elem := (ShortComplex.moduleCat_exact_iff _).mp hex
    let f_k : ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj T.obj₁) →ₗ[k]
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj T.obj₂) :=
      { toFun := ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map T.mor₁).hom
        map_add' := fun x y => ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map T.mor₁).hom.map_add x y
        map_smul' := fun r x => ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map T.mor₁).hom.map_smul (algebraMap k A r) x }
    let g_k : ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj T.obj₂) →ₗ[k]
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj T.obj₃) :=
      { toFun := ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map T.mor₂).hom
        map_add' := fun x y => ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map T.mor₂).hom.map_add x y
        map_smul' := fun r x => ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map T.mor₂).hom.map_smul (algebraMap k A r) x }
    have hker : LinearMap.ker g_k = LinearMap.range f_k := by
      ext x₂
      constructor
      · intro hx₂; exact hex_elem x₂ hx₂
      · rintro ⟨x₁, rfl⟩
        exact congrArg (fun φ : ModuleCat.Hom _ _ => φ.hom x₁) hcomp0
    have hfin_ker : Module.Finite k (LinearMap.ker g_k) := by
      rw [hker]
      exact Module.Finite.of_surjective f_k.rangeRestrict (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩)
    have hfin_quot : Module.Finite k (((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj T.obj₂) ⧸
        LinearMap.ker g_k) := by
      haveI : IsNoetherian k ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj T.obj₃) :=
        isNoetherian_of_isNoetherianRing_of_finite k _
      have hfin_rng : Module.Finite k (LinearMap.range g_k) := inferInstance
      exact Module.Finite.equiv (LinearMap.quotKerEquivRange g_k).symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker g_k)
  · obtain ⟨a₁, b₁, h₁b⟩ := h₁.2
    obtain ⟨a₃, b₃, h₃b⟩ := h₃.2
    refine ⟨min a₁ a₃, max b₁ b₃, fun i hi => ?_⟩
    have hz₁ : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj T.obj₁) :=
      h₁b i (by omega)
    have hz₃ : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj T.obj₃) :=
      h₃b i (by omega)
    have hcomp0 : ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map T.mor₁) ≫
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map T.mor₂) = 0 := by
      rw [← Functor.map_comp, Pretriangulated.comp_distTriang_mor_zero₁₂ T hT, Functor.map_zero]
    have hex : (ShortComplex.mk
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map T.mor₁)
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map T.mor₂)
        hcomp0).Exact :=
      DerivedCategory.HomologySequence.exact₂ T hT i
    have hex_elem := (ShortComplex.moduleCat_exact_iff _).mp hex
    have hsub₁ := ModuleCat.isZero_iff_subsingleton.mp hz₁
    have hsub₃ := ModuleCat.isZero_iff_subsingleton.mp hz₃
    refine ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y => ?_⟩
    have hxy : x - y = 0 := by
      obtain ⟨x₁, hx₁⟩ := hex_elem (x - y) (hsub₃.elim _ 0)
      have hx₁0 : x₁ = 0 := hsub₁.elim x₁ 0
      rw [← hx₁, hx₁0, map_zero]
    exact sub_eq_zero.mp hxy

/-- **Proved Triangulated Subcategory Structure on `D^b(mod-A)`** (so `DbE6 k` and `DbA2 k`
inherit genuine `Pretriangulated` and `Linear k` instances automatically!). -/
instance isBoundedFinDim_isTriangulated (k : Type u) [Field k] (A : Type u)
    [Ring A] [Algebra k A] :
    letI := HasDerivedCategory.standard (ModuleCat.{u} A)
    (isBoundedFinDim k A).IsTriangulated :=
  let := HasDerivedCategory.standard (ModuleCat.{u} A)
  {}

/-- Bounded derived category `D^b(E₆) := D^b(mod-k Q_{E_6})` of representations of the
bipartite `E₆` Dynkin quiver (Theorem 1.2 of the paper & Theorem 5.6). -/
abbrev DbE6 (k : Type u) [Field k] :=
  BoundedFinDimDerived k (PathAlgebra k E6Bipartite)

/-- Bounded derived category `D^b(A₂) := D^b(mod-k A₂)` (Proposition 5.4 of the paper). -/
abbrev DbA2 (k : Type u) [Field k] :=
  BoundedFinDimDerived k (PathAlgebra k A2Quiver)

/-- Concrete compiled example: the regular module `ℚ Q_{E_6}` concentrated in degree `0`
belongs to `D^b(E₆)` (`isBoundedFinDim ℚ (PathAlgebra ℚ E6Bipartite)`)! -/
theorem regularModule_in_DbE6 :
    letI := HasDerivedCategory.standard (ModuleCat.{0} (PathAlgebra ℚ E6Bipartite))
    isBoundedFinDim ℚ (PathAlgebra ℚ E6Bipartite)
      ((DerivedCategory.singleFunctor (ModuleCat.{0} (PathAlgebra ℚ E6Bipartite)) 0).obj
        (ModuleCat.of (PathAlgebra ℚ E6Bipartite) (PathAlgebra ℚ E6Bipartite))) := by
  let := HasDerivedCategory.standard (ModuleCat.{0} (PathAlgebra ℚ E6Bipartite))
  let A := PathAlgebra ℚ E6Bipartite
  let M := ModuleCat.of A A
  constructor
  · intro i
    letI : Module ℚ ((DerivedCategory.homologyFunctor (ModuleCat.{0} A) i).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{0} A) 0).obj M)) :=
      Module.compHom _ (algebraMap ℚ A)
    by_cases hi : i = 0
    · subst hi
      have hfinA : Module.Finite ℚ A :=
        Module.Finite.of_basis
          (Finsupp.basisSingleOne : Module.Basis (PathBasis E6Bipartite) ℚ (PathBasis E6Bipartite →₀ ℚ))
      let eIso := (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{0} A) 0).app M
      let eLin : A ≃ₗ[ℚ] ((DerivedCategory.homologyFunctor (ModuleCat.{0} A) 0).obj
          ((DerivedCategory.singleFunctor (ModuleCat.{0} A) 0).obj M)) :=
        { toFun := eIso.inv.hom
          invFun := eIso.hom.hom
          left_inv := fun x => congrFun (congrArg (fun f : M ⟶ M => (f.hom : A → A)) eIso.inv_hom_id) x
          right_inv := fun x => congrFun (congrArg (fun f => f.hom) eIso.hom_inv_id) x
          map_add' := fun x y => eIso.inv.hom.map_add x y
          map_smul' := fun r x => by
            rw [Algebra.smul_def]
            exact eIso.inv.hom.map_smul (algebraMap ℚ A r) x }
      exact Module.Finite.equiv eLin
    · have hz : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} A) i).obj
          ((DerivedCategory.singleFunctor (ModuleCat.{0} A) 0).obj M)) :=
        isZero_homologyFunctor_singleFunctor M i hi
      have hsub : Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{0} A) i).obj
          ((DerivedCategory.singleFunctor (ModuleCat.{0} A) 0).obj M)) :=
        ModuleCat.isZero_iff_subsingleton.mp hz
      exact ⟨⟨∅, by ext x; simp [hsub.elim x 0]⟩⟩
  · refine ⟨0, 0, fun i hi => ?_⟩
    exact isZero_homologyFunctor_singleFunctor M i (by omega)

/-! ### 5. DG-Algebras, DG-Categories, Homotopy Category `H^0(𝒜)`, and DG-Enhancements -/

/-- Koszul sign `(-1)^i` for `i : ℤ`. -/
def koszulSign (k : Type u) [CommRing k] (i : ℤ) : k :=
  if Even i then 1 else -1

/-- A **differential graded `k`-algebra (`DGA`)** ([Bon89, BK90, Kel94]):
`ℤ`-graded `k`-module `carrier : ℤ → Type u` with associative unital graded multiplication
and degree `+1` differential `d` satisfying `d² = 0`, `d(1) = 0`, and the graded Leibniz rule. -/
structure DGAlgebra (k : Type u) [CommRing k] where
  carrier : ℤ → Type u
  [addCommGroup : ∀ i : ℤ, AddCommGroup (carrier i)]
  [module : ∀ i : ℤ, Module k (carrier i)]
  mul : ∀ {i j : ℤ}, carrier i →ₗ[k] carrier j →ₗ[k] carrier (i + j)
  one : carrier 0
  d : ∀ {i : ℤ}, carrier i →ₗ[k] carrier (i + 1)
  d_sq : ∀ {i : ℤ} (x : carrier i), d (d x) = 0
  d_one : d one = 0
  mul_assoc : ∀ {i j l : ℤ} (a : carrier i) (b : carrier j) (c : carrier l),
    cast (congrArg carrier (add_assoc i j l)) (mul (mul a b) c) = mul a (mul b c)
  one_mul : ∀ {i : ℤ} (a : carrier i),
    cast (congrArg carrier (zero_add i)) (mul one a) = a
  mul_one : ∀ {i : ℤ} (a : carrier i),
    cast (congrArg carrier (add_zero i)) (mul a one) = a
  leibniz : ∀ {i j : ℤ} (a : carrier i) (b : carrier j),
    d (mul a b) =
      cast (congrArg carrier (by omega : (i + 1) + j = (i + j) + 1)) (mul (d a) b) +
      koszulSign k i • cast (congrArg carrier (by omega : i + (j + 1) = (i + j) + 1)) (mul a (d b))

attribute [instance] DGAlgebra.addCommGroup DGAlgebra.module

/-- A **differential graded `k`-category** (`DGCategory k`, [BK90, Kel94]):
objects `Obj`, `ℤ`-graded `k`-module complexes `Hom X Y`, associative unital graded composition
`comp`, and degree `+1` differential `d` satisfying `d² = 0`, `d(id) = 0`, and graded Leibniz. -/
structure DGCategory (k : Type u) [CommRing k] where
  Obj : Type u
  Hom : Obj → Obj → ℤ → Type u
  [addCommGroup : ∀ X Y i, AddCommGroup (Hom X Y i)]
  [module : ∀ X Y i, Module k (Hom X Y i)]
  comp : ∀ {X Y Z : Obj} {i j : ℤ}, Hom Y Z i →ₗ[k] Hom X Y j →ₗ[k] Hom X Z (i + j)
  id : ∀ X : Obj, Hom X X 0
  d : ∀ {X Y : Obj} {i : ℤ}, Hom X Y i →ₗ[k] Hom X Y (i + 1)
  d_sq : ∀ {X Y : Obj} {i : ℤ} (f : Hom X Y i), d (d f) = 0
  d_id : ∀ X : Obj, d (id X) = 0
  comp_assoc : ∀ {W X Y Z : Obj} {i j l : ℤ}
    (h : Hom Y Z i) (g : Hom X Y j) (f : Hom W X l),
    cast (congrArg (Hom W Z) (add_assoc i j l)) (comp (comp h g) f) = comp h (comp g f)
  id_comp : ∀ {X Y : Obj} {i : ℤ} (f : Hom X Y i),
    cast (congrArg (Hom X Y) (zero_add i)) (comp (id Y) f) = f
  comp_id : ∀ {X Y : Obj} {i : ℤ} (f : Hom X Y i),
    cast (congrArg (Hom X Y) (add_zero i)) (comp f (id X)) = f
  leibniz : ∀ {X Y Z : Obj} {i j : ℤ} (g : Hom Y Z i) (f : Hom X Y j),
    d (comp g f) =
      cast (congrArg (Hom X Z) (by omega : (i + 1) + j = (i + j) + 1)) (comp (d g) f) +
      koszulSign k i • cast (congrArg (Hom X Z) (by omega : i + (j + 1) = (i + j) + 1)) (comp g (d f))

attribute [instance] DGCategory.addCommGroup DGCategory.module

namespace DGCategory

variable {k : Type u} [CommRing k] (𝒜 : DGCategory k)

private lemma cast_add {α : ℤ → Type u} [∀ i, AddCommGroup (α i)] {m n : ℤ} (h : m = n)
    (x y : α m) : cast (congrArg α h) (x + y) = cast (congrArg α h) x + cast (congrArg α h) y := by
  subst h; rfl

private lemma cast_smul {α : ℤ → Type u} [∀ i, AddCommGroup (α i)] [∀ i, Module k (α i)]
    {m n : ℤ} (h : m = n) (r : k) (x : α m) :
    cast (congrArg α h) (r • x) = r • cast (congrArg α h) x := by
  subst h; rfl

private lemma cast_zero' {α : ℤ → Type u} [∀ i, AddCommGroup (α i)] {m n : ℤ} (h : m = n) :
    cast (congrArg α h) (0 : α m) = (0 : α n) := by
  subst h; rfl

/-- Degree-`0` cocycles `Z^0(Hom(X, Y)) = ker(d : Hom^0(X, Y) → Hom^1(X, Y))`. -/
def zeroCycles (X Y : 𝒜.Obj) : Submodule k (𝒜.Hom X Y 0) :=
  LinearMap.ker (𝒜.d (X := X) (Y := Y) (i := 0))

/-- Degree-`0` coboundaries `B^0(Hom(X, Y)) = im(d : Hom^{-1}(X, Y) → Hom^0(X, Y))` inside `Z^0`. -/
def zeroBoundaries (X Y : 𝒜.Obj) : Submodule k (𝒜.zeroCycles X Y) where
  carrier := { f | ∃ h : 𝒜.Hom X Y (-1),
    cast (congrArg (𝒜.Hom X Y) (by omega : (-1 : ℤ) + 1 = 0)) (𝒜.d h) = f.1 }
  zero_mem' := ⟨0, by rw [map_zero, cast_zero' (by omega)]; rfl⟩
  add_mem' := by
    rintro a b ⟨ha, hha⟩ ⟨hb, hhb⟩
    refine ⟨ha + hb, ?_⟩
    rw [map_add, cast_add (by omega), hha, hhb]; rfl
  smul_mem' := by
    rintro r a ⟨ha, hha⟩
    refine ⟨r • ha, ?_⟩
    rw [map_smul, cast_smul (by omega), hha]; rfl

/-- Objects of the **homotopy category `H^0(𝒜)`**. -/
structure H0Obj (𝒜 : DGCategory k) where
  val : 𝒜.Obj

/-- Morphisms in `H^0(𝒜)`: `H^0(Hom_𝒜(X, Y)) := Z^0(X, Y) ⧸ B^0(X, Y)`. -/
abbrev H0Hom (X Y : H0Obj 𝒜) := (𝒜.zeroCycles X.val Y.val) ⧸ (𝒜.zeroBoundaries X.val Y.val)

/-- Composition of degree-0 cocycles lands in degree-0 cocycles (by graded Leibniz). -/
def compCycles {X Y Z : 𝒜.Obj} (g : 𝒜.zeroCycles Y Z) (f : 𝒜.zeroCycles X Y) :
    𝒜.zeroCycles X Z :=
  ⟨𝒜.comp g.1 f.1, by
    change 𝒜.d (𝒜.comp g.1 f.1) = 0
    rw [𝒜.leibniz g.1 f.1]
    have hg : 𝒜.d g.1 = 0 := g.2
    have hf : 𝒜.d f.1 = 0 := f.2
    rw [hg, hf, map_zero, LinearMap.zero_apply, map_zero,
      cast_zero' (by omega), smul_zero]
    exact add_zero 0⟩

private lemma cast_d_eq {X Y : 𝒜.Obj} {m n : ℤ} (hm : m = n) (u : 𝒜.Hom X Y m) :
    cast (congrArg (𝒜.Hom X Y) (congrArg (· + 1) hm)) (𝒜.d u) =
      𝒜.d (cast (congrArg (𝒜.Hom X Y) hm) u) := by
  subst hm; rfl

lemma compCycles_boundary_left {X Y Z : 𝒜.Obj}
    {g : 𝒜.zeroCycles Y Z} (hg : g ∈ 𝒜.zeroBoundaries Y Z) (f : 𝒜.zeroCycles X Y) :
    𝒜.compCycles g f ∈ 𝒜.zeroBoundaries X Z := by
  rcases hg with ⟨h, hh⟩
  refine ⟨cast (congrArg (𝒜.Hom X Z) (by omega : (-1 : ℤ) + 0 = -1)) (𝒜.comp h f.1), ?_⟩
  have hleib : 𝒜.d (𝒜.comp h f.1) =
      cast (congrArg (𝒜.Hom X Z) (by omega : ((-1 : ℤ) + 1) + 0 = ((-1 : ℤ) + 0) + 1))
        (𝒜.comp (𝒜.d h) f.1) := by
    have h1 := 𝒜.leibniz h f.1
    have hf0 : 𝒜.d f.1 = 0 := f.2
    rw [hf0, map_zero, cast_zero' (by omega), smul_zero] at h1
    exact h1.trans (add_zero _)
  have hstep1 : cast (congrArg (𝒜.Hom X Z) (by omega : (-1 : ℤ) + 1 = 0))
      (𝒜.d (cast (congrArg (𝒜.Hom X Z) (by omega : (-1 : ℤ) + 0 = -1)) (𝒜.comp h f.1))) =
      cast (congrArg (𝒜.Hom X Z) (by omega : ((-1 : ℤ) + 0) + 1 = 0)) (𝒜.d (𝒜.comp h f.1)) := by
    rw [← 𝒜.cast_d_eq (by omega : (-1 : ℤ) + 0 = -1) (𝒜.comp h f.1), cast_cast]
  rw [hstep1, hleib, cast_cast]
  change cast (congrArg (𝒜.Hom X Z) (by omega : ((-1 : ℤ) + 1) + 0 = 0)) (𝒜.comp (𝒜.d h) f.1) =
    𝒜.comp g.1 f.1
  rw [← hh]
  generalize 𝒜.d h = u
  have hcast_comp : ∀ {m : ℤ} (hm : m = 0) (v : 𝒜.Hom Y Z m),
      cast (congrArg (𝒜.Hom X Z) (by omega : m + 0 = 0)) (𝒜.comp v f.1) =
        𝒜.comp (cast (congrArg (𝒜.Hom Y Z) hm) v) f.1 := by
    rintro _ rfl v; rfl
  exact hcast_comp (by omega) u

lemma compCycles_boundary_right {X Y Z : 𝒜.Obj}
    (g : 𝒜.zeroCycles Y Z) {f : 𝒜.zeroCycles X Y} (hf : f ∈ 𝒜.zeroBoundaries X Y) :
    𝒜.compCycles g f ∈ 𝒜.zeroBoundaries X Z := by
  rcases hf with ⟨h, hh⟩
  refine ⟨cast (congrArg (𝒜.Hom X Z) (by omega : (0 : ℤ) + (-1) = -1)) (𝒜.comp g.1 h), ?_⟩
  have hleib : 𝒜.d (𝒜.comp g.1 h) =
      cast (congrArg (𝒜.Hom X Z) (by omega : (0 : ℤ) + ((-1 : ℤ) + 1) = ((0 : ℤ) + (-1)) + 1))
        (𝒜.comp g.1 (𝒜.d h)) := by
    have h1 := 𝒜.leibniz g.1 h
    have hg0 : 𝒜.d g.1 = 0 := g.2
    have hsign : koszulSign k 0 = 1 := by simp [koszulSign]
    rw [hg0, map_zero, LinearMap.zero_apply, cast_zero' (by omega), hsign, one_smul] at h1
    exact h1.trans (zero_add _)
  have hstep1 : cast (congrArg (𝒜.Hom X Z) (by omega : (-1 : ℤ) + 1 = 0))
      (𝒜.d (cast (congrArg (𝒜.Hom X Z) (by omega : (0 : ℤ) + (-1) = -1)) (𝒜.comp g.1 h))) =
      cast (congrArg (𝒜.Hom X Z) (by omega : ((0 : ℤ) + (-1)) + 1 = 0)) (𝒜.d (𝒜.comp g.1 h)) := by
    rw [← 𝒜.cast_d_eq (by omega : (0 : ℤ) + (-1) = -1) (𝒜.comp g.1 h), cast_cast]
  rw [hstep1, hleib, cast_cast]
  change cast (congrArg (𝒜.Hom X Z) (by omega : (0 : ℤ) + ((-1 : ℤ) + 1) = 0)) (𝒜.comp g.1 (𝒜.d h)) =
    𝒜.comp g.1 f.1
  rw [← hh]
  generalize 𝒜.d h = u
  have hcast_comp : ∀ {m : ℤ} (hm : m = 0) (v : 𝒜.Hom X Y m),
      cast (congrArg (𝒜.Hom X Z) (by omega : (0 : ℤ) + m = 0)) (𝒜.comp g.1 v) =
        𝒜.comp g.1 (cast (congrArg (𝒜.Hom X Y) hm) v) := by
    rintro _ rfl v; rfl
  exact hcast_comp (by omega) u

/-- Well-defined composition in `H^0(𝒜)`. -/
def h0Comp {X Y Z : H0Obj 𝒜} (f : 𝒜.H0Hom X Y) (g : 𝒜.H0Hom Y Z) : 𝒜.H0Hom X Z :=
  Quotient.liftOn₂' g f (fun g₀ f₀ => Submodule.Quotient.mk (𝒜.compCycles g₀ f₀)) (by
    intro g₁ f₁ g₂ f₂ hg hf
    rw [Submodule.quotientRel_def] at hg hf
    rw [Submodule.Quotient.eq]
    have hsplit : 𝒜.compCycles g₁ f₁ - 𝒜.compCycles g₂ f₂ =
        𝒜.compCycles (g₁ - g₂) f₁ + 𝒜.compCycles g₂ (f₁ - f₂) := by
      apply Subtype.ext
      change 𝒜.comp g₁.1 f₁.1 - 𝒜.comp g₂.1 f₂.1 =
        𝒜.comp (g₁.1 - g₂.1) f₁.1 + 𝒜.comp g₂.1 (f₁.1 - f₂.1)
      simp [map_sub]
    rw [hsplit]
    exact Submodule.add_mem _ (𝒜.compCycles_boundary_left hg f₁) (𝒜.compCycles_boundary_right g₂ hf))

/-- Genuine `Category` instance on the homotopy category `H^0(𝒜)` of any DG-category `𝒜`! -/
instance : Category (H0Obj 𝒜) where
  Hom X Y := 𝒜.H0Hom X Y
  id X := Submodule.Quotient.mk ⟨𝒜.id X.val, 𝒜.d_id X.val⟩
  comp f g := 𝒜.h0Comp f g
  id_comp f := by
    refine Quotient.inductionOn f fun f₀ => ?_
    change Submodule.Quotient.mk (𝒜.compCycles f₀ ⟨𝒜.id _, _⟩) = Submodule.Quotient.mk f₀
    congr 1
    exact Subtype.ext (𝒜.comp_id f₀.1)
  comp_id f := by
    refine Quotient.inductionOn f fun f₀ => ?_
    change Submodule.Quotient.mk (𝒜.compCycles ⟨𝒜.id _, _⟩ f₀) = Submodule.Quotient.mk f₀
    congr 1
    exact Subtype.ext (𝒜.id_comp f₀.1)
  assoc f g h := by
    refine Quotient.inductionOn₃ f g h fun f₀ g₀ h₀ => ?_
    change Submodule.Quotient.mk (𝒜.compCycles h₀ (𝒜.compCycles g₀ f₀)) =
      Submodule.Quotient.mk (𝒜.compCycles (𝒜.compCycles h₀ g₀) f₀)
    congr 1
    exact Subtype.ext (𝒜.comp_assoc h₀.1 g₀.1 f₀.1).symm

end DGCategory

/-- A **DG-enhancement** of a `k`-linear category `C` ([BK90, Kel94]):
a DG-category `𝒜` over `k` together with an equivalence `H^0(𝒜) ≌ C`. -/
structure DGEnhancement (k : Type u) [CommRing k] (C : Type u) [Category C] where
  dgCat : DGCategory k
  equivH0 : DGCategory.H0Obj dgCat ≌ C

/-- Two-sided bimodule complex over `A ⊗_k Aᵐᵒᵖ` (for derived Picard / two-sided tilting
realization of dg-autoequivalences, [Yek99, RZ03], Theorem 5.6 of the paper). -/
abbrev BimoduleDerived (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] :=
  letI := HasDerivedCategory.standard (ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ))
  DerivedCategory (ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ))

/-! ### 6. Concrete Compiled DG Examples: Formal DGA & 1-Object DG-Category of `ℚ Q_{E_6}` -/

/-- Degree-0 carrier type for a formal DGA: `R` in degree `0`, `PUnit` in all nonzero degrees. -/
def FormalCarrier (R : Type u) : ℤ → Type u
  | 0 => R
  | Int.ofNat (_ + 1) => PUnit
  | Int.negSucc _ => PUnit

instance formalCarrierAddCommGroup {R : Type u} [Ring R] : ∀ i : ℤ, AddCommGroup (FormalCarrier R i)
  | 0 => inferInstanceAs (AddCommGroup R)
  | Int.ofNat (_ + 1) => inferInstanceAs (AddCommGroup PUnit)
  | Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit)

instance formalCarrierModule {k : Type u} [CommRing k] {R : Type u} [Ring R] [Algebra k R] :
    ∀ i : ℤ, Module k (FormalCarrier R i)
  | 0 => inferInstanceAs (Module k R)
  | Int.ofNat (_ + 1) => inferInstanceAs (Module k PUnit)
  | Int.negSucc _ => inferInstanceAs (Module k PUnit)

private lemma formalCarrier_subsingleton {R : Type u} {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (FormalCarrier R i) := by
  cases i with
  | ofNat n =>
    cases n with
    | zero => exact absurd rfl hi
    | succ m => exact inferInstanceAs (Subsingleton PUnit)
  | negSucc n => exact inferInstanceAs (Subsingleton PUnit)

/-- Graded multiplication on `FormalCarrier R`: ring multiplication in degree `(0, 0)`, `0` otherwise. -/
def formalMul {k : Type u} [CommRing k] {R : Type u} [Ring R] [Algebra k R] :
    ∀ {i j : ℤ}, FormalCarrier R i →ₗ[k] FormalCarrier R j →ₗ[k] FormalCarrier R (i + j)
  | 0, 0 => LinearMap.mul k R
  | 0, Int.ofNat (_ + 1) => 0
  | 0, Int.negSucc _ => 0
  | Int.ofNat (_ + 1), _ => 0
  | Int.negSucc _, _ => 0

private lemma formalMul_eq_zero {k : Type u} [CommRing k] {R : Type u} [Ring R] [Algebra k R]
    {i j : ℤ} (h : i ≠ 0 ∨ j ≠ 0) (a : FormalCarrier R i) (b : FormalCarrier R j) :
    formalMul (k := k) a b = 0 := by
  cases i with
  | ofNat ni =>
    cases ni with
    | zero =>
      cases j with
      | ofNat nj =>
        cases nj with
        | zero => rcases h with h | h <;> exact absurd rfl h
        | succ _ => rfl
      | negSucc _ => rfl
    | succ _ => rfl
  | negSucc _ => rfl

/-- Any associative `k`-algebra `R` regarded as a formal DG-algebra concentrated in degree `0`
with `d = 0`. -/
def formalDGA (k : Type u) [CommRing k] (R : Type u) [Ring R] [Algebra k R] : DGAlgebra k where
  carrier := FormalCarrier R
  addCommGroup := formalCarrierAddCommGroup
  module := formalCarrierModule
  mul := @formalMul k _ R _ _
  one := (1 : R)
  d := 0
  d_sq _ := rfl
  d_one := rfl
  mul_assoc {i j l} a b c := by
    by_cases h0 : i = 0 ∧ j = 0 ∧ l = 0
    · rcases h0 with ⟨rfl, rfl, rfl⟩
      exact _root_.mul_assoc (show R from a) (show R from b) (show R from c)
    · have hL : formalMul (k := k) (formalMul (k := k) a b) c = 0 := by
        by_cases hij : i ≠ 0 ∨ j ≠ 0
        · rw [formalMul_eq_zero hij a b, map_zero, LinearMap.zero_apply]
        · have hl : l ≠ 0 := by intro hl; exact h0 ⟨by tauto, by tauto, hl⟩
          exact formalMul_eq_zero (Or.inr hl) _ c
      have hR : formalMul (k := k) a (formalMul (k := k) b c) = 0 := by
        by_cases hjl : j ≠ 0 ∨ l ≠ 0
        · rw [formalMul_eq_zero hjl b c, map_zero]
        · have hi : i ≠ 0 := by intro hi; exact h0 ⟨hi, by tauto, by tauto⟩
          exact formalMul_eq_zero (Or.inl hi) a _
      rw [hL, hR]
      exact DGCategory.cast_zero' (add_assoc i j l)
  one_mul {i} a := by
    cases i with
    | ofNat n =>
      cases n with
      | zero => exact _root_.one_mul (show R from a)
      | succ m => exact (formalCarrier_subsingleton (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero m))).elim _ _
    | negSucc m => exact (formalCarrier_subsingleton (Int.negSucc_ne_zero m)).elim _ _
  mul_one {i} a := by
    cases i with
    | ofNat n =>
      cases n with
      | zero => exact _root_.mul_one (show R from a)
      | succ m => exact (formalCarrier_subsingleton (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero m))).elim _ _
    | negSucc m => exact (formalCarrier_subsingleton (Int.negSucc_ne_zero m)).elim _ _
  leibniz {i j} a b := by
    change (0 : FormalCarrier R (i + j + 1)) = _
    rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, LinearMap.zero_apply, map_zero,
      DGCategory.cast_zero' (by omega), DGCategory.cast_zero' (by omega), smul_zero, add_zero]

/-- Any DG-algebra `A` gives a 1-object DG-category `dgCatOfDGA A`. -/
def dgCatOfDGA {k : Type u} [CommRing k] (A : DGAlgebra k) : DGCategory k where
  Obj := PUnit
  Hom _ _ i := A.carrier i
  addCommGroup _ _ i := A.addCommGroup i
  module _ _ i := A.module i
  comp := A.mul
  id _ := A.one
  d := A.d
  d_sq := A.d_sq
  d_id _ := A.d_one
  comp_assoc := A.mul_assoc
  id_comp := A.one_mul
  comp_id := A.mul_one
  leibniz := A.leibniz

/-- **Concrete compiled DG-algebra & DG-category:** `ℚ Q_{E_6}` as a formal DGA and
1-object DG-category (with genuine `Category (H0Obj _)` instance!). -/
def e6PathFormalDGA : DGAlgebra ℚ := formalDGA ℚ (PathAlgebra ℚ E6Bipartite)
def e6PathDGCategory : DGCategory ℚ := dgCatOfDGA e6PathFormalDGA

end E6Adjoint.Derived
