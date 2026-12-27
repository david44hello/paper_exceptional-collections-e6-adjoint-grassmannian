-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.HopfAlgebra.Quotient
public import Mathlib.RingTheory.Bialgebra.Quotient
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic
public import E6Adjoint.Foundations.GroupSchemeHomogeneous

@[expose] public section

/-!
# the paper Geometry Foundation: `E₆` Root Datum, Cartan Cubic `I₃`, Affine Group Schemes
# `E₆` and `F₄`, Cayley Plane `E₆/P₁`, Homogeneous Bundles `𝒮^λ`, and Contact Extension `T̃_X`

Pure-Mathlib `v4.37.1` formalization of the geometric and representation-theoretic objects
of the paper (*Kuznetsov and Smirnov's (2021) Conjecture Proved for the `E₆` Adjoint Variety*):

1. **Bourbaki `E₆` root datum (§2.1):**
   - `e6CartanMatrix` (proved symmetric, `det = 3`), fundamental weights `ω`, Weyl vector `ρ_E6`,
     highest root `θ = ω₂ = α₁ + 2α₂ + 2α₃ + 3α₄ + 2α₅ + α₆` (proved),
     simple reflections `e6SimpleRefl` (proved involutive), outer diagram involution
     `e6DiagramSigma` (proved order 2 and Cartan-preserving),
   - `IsLP2Dominant`, `lp2Dual` (proved involutive, matching §2.1 formula verbatim),
     `lp2Rank` (`A₅` Weyl dimension formula with compiled ranks `1, 6, 21, 56, 20, 15, 35`).
2. **Cartan cubic `I₃` on `V(ω₁) ≅ M₃(k)³ ≅ k²⁷` and Cayley plane `E₆/P₁ ⊂ ℙ²⁶` (§4.1–4.2):**
   - `cartanCubicEval` (`det A + det B + det C - tr(ABC)`), proved homogeneous of degree 3,
   - `cartanCubicPoly : MvPolynomial (Fin 27) k`,
   - Reference non-degenerate vector `s0Vec = (I₃, 0, 0)` (proved `I₃(s₀) = 1`),
     singular vector `sSingVec = (I₃, I₃, I₃)` (proved `I₃ = 0`),
   - 27 Severi quadrics `cartanGradVanish` (`adj A = BC, adj B = CA, adj C = AB`) cutting out
     `E₆/P₁ ⊂ ℙ²⁶`, with compiled rank-1 `ℚ`-point `(E₁₁, 0, 0)`.
3. **Genuine Affine Group Schemes `SL_d`, `E₆ = Stab_{SL₂₇}(I₃)`, and `F₄ = Stab_{E₆}(s₀)`:**
   - General `isHopfIdeal_span`, `ClosedSubgroupScheme`, `SLGroupScheme k d`,
   - General proved **`polyInvIdeal_isHopfIdeal`** (for ANY polynomial `P ∈ MvPolynomial (Fin d) k`)
     and **`vecStabIdeal_isHopfIdeal`** (pointwise vector stabilizer in ANY `AffineGroupScheme`),
   - **`E6GroupScheme k : AffineGroupScheme k`** with 27-dim minuscule rep `e6MinusculeRep`,
   - **`F4GroupScheme k : AffineGroupScheme k`** with inclusion `f4ToE6 : GroupSchemeHom F4 E6`,
   - A rational matrix example preserving the cubic and fixing the reference vector,
     checked by `f4Sample_preserves_cartanCubic` and `f4Sample_fixes_s0`.
4. **Homogeneous Varieties, Irreducible Bundles `𝒮^λ`, Contact Extension `T̃_X`, and Zero Locus:**
   - `E6AdjointObjects` supplies the geometric data. The declarations do not classify the subgroups or the representations,
   - `S_bundle` (genuine `X.Modules` via `homogeneousVectorBundle`, proved `IsLocallyFreeOfRank`),
   - `IsNonSplitExtension` (non-split SES `0 → 𝒪_X → T̃_X → 𝒯_X → 0`),
   - `IsZeroLocusOfCosection` (scheme-theoretic zero locus `Z(s)` via ideal image of `s^∨`),
   - `cayleyPullback` and `cayleyPushforwardPlus` give separate legs for suitable scheme maps.
-/

noncomputable section

open Matrix MvPolynomial Coalgebra Bialgebra HopfAlgebra AlgebraicGeometry CategoryTheory
open CategoryTheory.Limits TensorProduct
open E6Adjoint.Bundles E6Adjoint.GroupScheme

namespace E6Adjoint.Geometry

universe u

/-! ### 1. Bourbaki `E₆` Root Datum, Weyl Reflections, Outer Involution `σ`, and `L_{P_2}` Weights -/

/-- Weight in the `E₆` weight lattice in Bourbaki fundamental-weight coordinates
`(a₁, a₂, a₃, a₄, a₅, a₆)` (0-indexed: `0 ↔ α₁, 1 ↔ α₂, 2 ↔ α₃, 3 ↔ α₄, 4 ↔ α₅, 5 ↔ α₆`). -/
abbrev E6Weight := Fin 6 → ℤ

/-- Bourbaki `E₆` Cartan matrix (branch node `α₂` at index `1`, connected to `α₄` at index `3`;
A₅ spine `1 - 3 - 4 - 5 - 6` at indices `0 - 2 - 3 - 4 - 5`). -/
def e6CartanMatrix : Matrix (Fin 6) (Fin 6) ℤ :=
  !![ 2,  0, -1,  0,  0,  0;
      0,  2,  0, -1,  0,  0;
     -1,  0,  2, -1,  0,  0;
      0, -1, -1,  2, -1,  0;
      0,  0,  0, -1,  2, -1;
      0,  0,  0,  0, -1,  2]

theorem e6CartanMatrix_isSymm : e6CartanMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem e6CartanMatrix_det : e6CartanMatrix.det = 3 := by
  have h : e6CartanMatrix.det =
      ∑ i : Fin 6, (-1 : ℤ) ^ (i : ℕ) * e6CartanMatrix 0 i *
        (e6CartanMatrix.submatrix Fin.succ i.succAbove).det :=
    Matrix.det_succ_row_zero e6CartanMatrix
  rw [h, Fin.sum_univ_six]
  simp only [e6CartanMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const,
    Matrix.submatrix_apply, Matrix.det_succ_row_zero, Fin.sum_univ_five, Fin.sum_univ_four,
    Matrix.det_fin_three]
  decide

/-- Fundamental weight `ω_{i+1}` (`i : Fin 6`). -/
def fundWeight (i : Fin 6) : E6Weight := Pi.single i 1

/-- Weyl vector `ρ = ∑_{i=1}^6 ω_i = (1, 1, 1, 1, 1, 1)`. -/
def rhoE6 : E6Weight := fun _ => 1

/-- Highest root `θ = α₁ + 2α₂ + 2α₃ + 3α₄ + 2α₅ + α₆` in simple-root coordinates. -/
def highestRootSimpleCoords : Fin 6 → ℤ := ![1, 2, 2, 3, 2, 1]

/-- **Verified §2.1 identity:** `θ = ω₂` (i.e. `A_{E_6} · (1,2,2,3,2,1)ᵀ = (0,1,0,0,0,0)ᵀ`). -/
theorem highestRoot_eq_omega2 : e6CartanMatrix.mulVec highestRootSimpleCoords = fundWeight 1 := by
  decide

/-- Simple reflection `s_i` acting on `E₆` weights in fundamental-weight coordinates. -/
def e6SimpleRefl (i : Fin 6) (lam : E6Weight) : E6Weight :=
  fun j => lam j - lam i * e6CartanMatrix i j

theorem e6SimpleRefl_invol (i : Fin 6) (lam : E6Weight) :
    e6SimpleRefl i (e6SimpleRefl i lam) = lam := by
  funext j
  have hdiag : e6CartanMatrix i i = 2 := by fin_cases i <;> rfl
  simp only [e6SimpleRefl, hdiag]
  ring

/-- The unique non-trivial `E₆` Dynkin diagram involution `σ`:
swaps `1 ↔ 6` (`0 ↔ 5`) and `3 ↔ 5` (`2 ↔ 4`), fixes `2` (`1`) and `4` (`3`). -/
def e6DiagramSigma : Equiv.Perm (Fin 6) where
  toFun
    | ⟨0, _⟩ => 5
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 4
    | ⟨3, _⟩ => 3
    | ⟨4, _⟩ => 2
    | ⟨5, _⟩ => 0
  invFun
    | ⟨0, _⟩ => 5
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 4
    | ⟨3, _⟩ => 3
    | ⟨4, _⟩ => 2
    | ⟨5, _⟩ => 0
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem e6DiagramSigma_sq : e6DiagramSigma * e6DiagramSigma = 1 := by
  ext i; fin_cases i <;> rfl

theorem e6DiagramSigma_preserves_cartan (i j : Fin 6) :
    e6CartanMatrix (e6DiagramSigma i) (e6DiagramSigma j) = e6CartanMatrix i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Action of the outer involution `σ` on `E₆` weights. -/
def sigmaWeight (lam : E6Weight) : E6Weight := fun i => lam (e6DiagramSigma i)

theorem sigmaWeight_invol (lam : E6Weight) : sigmaWeight (sigmaWeight lam) = lam := by
  funext i; fin_cases i <;> rfl

/-- `L_{P_2}`-dominance predicate (§2.1): `a₁, a₃, a₄, a₅, a₆ ≥ 0` with `a₂ ∈ ℤ` arbitrary. -/
def IsLP2Dominant (lam : E6Weight) : Prop :=
  0 ≤ lam 0 ∧ 0 ≤ lam 2 ∧ 0 ≤ lam 3 ∧ 0 ≤ lam 4 ∧ 0 ≤ lam 5

/-- `E₆`-dominance predicate: all six fundamental coordinates non-negative. -/
def IsE6Dominant (lam : E6Weight) : Prop :=
  ∀ i : Fin 6, 0 ≤ lam i

/-- Exact `L_{P_2}`-duality on weights (`-w_0^{A_5}(λ)`, §2.1):
`(a₁, a₂, a₃, a₄, a₅, a₆)^∨ = (a₆, -a₂ - a₁ - 2a₃ - 3a₄ - 2a₅ - a₆, a₅, a₄, a₃, a₁)`. -/
def lp2Dual (lam : E6Weight) : E6Weight :=
  ![lam 5, -lam 1 - lam 0 - 2 * lam 2 - 3 * lam 3 - 2 * lam 4 - lam 5,
    lam 4, lam 3, lam 2, lam 0]

theorem lp2Dual_invol (lam : E6Weight) : lp2Dual (lp2Dual lam) = lam := by
  funext i; fin_cases i <;> simp [lp2Dual] <;> ring

theorem lp2Dual_omega1 : lp2Dual (fundWeight 0) = fundWeight 5 - fundWeight 1 := by
  decide

theorem lp2Dual_omega6 : lp2Dual (fundWeight 5) = fundWeight 0 - fundWeight 1 := by
  decide

theorem lp2Dual_omega4_m1 :
    lp2Dual (fundWeight 3 - fundWeight 1) = fundWeight 3 - 2 • fundWeight 1 := by
  decide

/-- Exact Weyl dimension formula for the irreducible `L_{P_2}`-representation of highest weight `λ`
(type `A₅` with Dynkin labels `d = (a₁, a₃, a₄, a₅, a₆)`). -/
def a5WeylDim (d0 d1 d2 d3 d4 : ℕ) : ℕ :=
  let s01 := d0 + 1
  let s12 := d1 + 1
  let s23 := d2 + 1
  let s34 := d3 + 1
  let s45 := d4 + 1
  let s02 := s01 + s12
  let s13 := s12 + s23
  let s24 := s23 + s34
  let s35 := s34 + s45
  let s03 := s02 + s23
  let s14 := s13 + s34
  let s25 := s24 + s45
  let s04 := s03 + s34
  let s15 := s14 + s45
  let s05 := s04 + s45
  (s01 * s12 * s23 * s34 * s45 *
   s02 * s13 * s24 * s35 *
   s03 * s14 * s25 *
   s04 * s15 *
   s05) / 34560

/-- Rank of the irreducible homogeneous bundle `𝒮^λ` for an `L_{P_2}`-dominant weight `λ`. -/
def lp2Rank (lam : E6Weight) : ℕ :=
  a5WeylDim (lam 0).toNat (lam 2).toNat (lam 3).toNat (lam 4).toNat (lam 5).toNat

theorem lp2Rank_O : lp2Rank 0 = 1 := by decide
theorem lp2Rank_omega1 : lp2Rank (fundWeight 0) = 6 := by decide
theorem lp2Rank_omega6 : lp2Rank (fundWeight 5) = 6 := by decide
theorem lp2Rank_2omega1 : lp2Rank (2 • fundWeight 0) = 21 := by decide
theorem lp2Rank_3omega1 : lp2Rank (3 • fundWeight 0) = 56 := by decide
theorem lp2Rank_omega4_m1 : lp2Rank (fundWeight 3 - fundWeight 1) = 20 := by decide
theorem lp2Rank_omega5_m1 : lp2Rank (fundWeight 4 - fundWeight 1) = 15 := by decide
theorem lp2Rank_omega1_omega6_m1 : lp2Rank (fundWeight 0 + fundWeight 5 - fundWeight 1) = 35 := by
  decide

/-! ### 2. The Cartan Cubic Form `I₃` on `V(ω₁) ≅ M₃(k)³ ≅ k²⁷` and Cayley Plane Quadrics -/

/-- Explicit bijection `Fin 3 × Fin 3 × Fin 3 ≃ Fin 27` splitting `k²⁷` into
three `3 × 3` matrix blocks `M₃(k) ⊕ M₃(k) ⊕ M₃(k)` (the Freudenthal / Dickson `SL₃³`
model of the 27-dimensional minuscule representation `V(ω₁)` of `E₆`). -/
def idx27 (b r c : Fin 3) : Fin 27 :=
  ⟨9 * b.1 + 3 * r.1 + c.1, by omega⟩

/-- Extract block `b ∈ {0, 1, 2}` as a `3 × 3` matrix from a vector `v : Fin 27 → R`. -/
def blockMat {R : Type*} (v : Fin 27 → R) (b : Fin 3) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun r c => v (idx27 b r c)

/-- The **Cartan cubic form** `I₃ : V(ω₁) → R` in the Freudenthal `M₃ ⊕ M₃ ⊕ M₃` model:
`I₃(A, B, C) = det(A) + det(B) + det(C) - tr(A B C)`. -/
def cartanCubicEval {R : Type*} [CommRing R] (v : Fin 27 → R) : R :=
  (blockMat v 0).det + (blockMat v 1).det + (blockMat v 2).det -
    (blockMat v 0 * blockMat v 1 * blockMat v 2).trace

/-- **Proved homogeneity:** `I₃(c · v) = c³ · I₃(v)`. -/
theorem cartanCubicEval_smul {R : Type*} [CommRing R] (c : R) (v : Fin 27 → R) :
    cartanCubicEval (fun i => c * v i) = c ^ 3 * cartanCubicEval v := by
  have hb : ∀ b : Fin 3, blockMat (fun i => c * v i) b = c • blockMat v b := by
    intro b; ext r c'; rfl
  have htr : ((c • blockMat v 0) * (c • blockMat v 1) * (c • blockMat v 2)).trace =
      c ^ 3 * (blockMat v 0 * blockMat v 1 * blockMat v 2).trace := by
    have hmul : (c • blockMat v 0) * (c • blockMat v 1) * (c • blockMat v 2) =
        c ^ 3 • (blockMat v 0 * blockMat v 1 * blockMat v 2) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hmul, Matrix.trace_smul, smul_eq_mul]
  simp only [cartanCubicEval, hb, Matrix.det_smul, Fintype.card_fin, htr]
  ring

/-- The Cartan cubic as an explicit polynomial `I₃ ∈ k[X₀, ..., X₂₆]`. -/
def cartanCubicPoly (k : Type u) [CommRing k] : MvPolynomial (Fin 27) k :=
  cartanCubicEval (fun i : Fin 27 => (MvPolynomial.X i : MvPolynomial (Fin 27) k))

/-- Evaluating `cartanCubicPoly` at any vector `v : Fin 27 → R` equals `cartanCubicEval v`. -/
theorem aeval_cartanCubicPoly {k : Type u} [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    (v : Fin 27 → R) :
    MvPolynomial.aeval v (cartanCubicPoly k) = cartanCubicEval v := by
  unfold cartanCubicPoly cartanCubicEval
  simp only [map_sub, map_add]
  have hdet : ∀ b : Fin 3,
      MvPolynomial.aeval v (blockMat (fun i => (MvPolynomial.X i : MvPolynomial (Fin 27) k)) b).det =
      (blockMat v b).det := by
    intro b
    simp only [Matrix.det_fin_three, map_add, map_sub, map_mul, blockMat, Matrix.of_apply,
      MvPolynomial.aeval_X]
  have htr : MvPolynomial.aeval v
      (blockMat (fun i => (MvPolynomial.X i : MvPolynomial (Fin 27) k)) 0 *
       blockMat (fun i => (MvPolynomial.X i : MvPolynomial (Fin 27) k)) 1 *
       blockMat (fun i => (MvPolynomial.X i : MvPolynomial (Fin 27) k)) 2).trace =
      (blockMat v 0 * blockMat v 1 * blockMat v 2).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, blockMat, Matrix.of_apply,
      map_sum, map_mul, MvPolynomial.aeval_X]
  rw [hdet 0, hdet 1, hdet 2, htr]

/-- Reference non-degenerate vector `s₀ = (I₃, 0, 0) ∈ V(ω₁)` with `I₃(s₀) = 1`
(whose stabilizer in `E₆` is `F₄`, Proposition 4.1 of the paper). -/
def s0Vec (k : Type u) [CommRing k] : Fin 27 → k :=
  fun i => if i = idx27 0 0 0 ∨ i = idx27 0 1 1 ∨ i = idx27 0 2 2 then 1 else 0

theorem blockMat_s0Vec_0 (k : Type u) [CommRing k] : blockMat (s0Vec k) 0 = 1 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [blockMat, s0Vec, idx27]

theorem blockMat_s0Vec_1 (k : Type u) [CommRing k] : blockMat (s0Vec k) 1 = 0 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [blockMat, s0Vec, idx27]

theorem blockMat_s0Vec_2 (k : Type u) [CommRing k] : blockMat (s0Vec k) 2 = 0 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [blockMat, s0Vec, idx27]

/-- **Concrete verification:** `I₃(s₀) = 1` (non-degenerate, `s₀ ∈ U = {I₃ ≠ 0}`). -/
theorem cartanCubic_s0Vec (k : Type u) [CommRing k] : cartanCubicEval (s0Vec k) = 1 := by
  simp [cartanCubicEval, blockMat_s0Vec_0, blockMat_s0Vec_1, blockMat_s0Vec_2]

/-- Concrete singular vector `(I₃, I₃, I₃)` lying on the Cartan cubic hypersurface `{I₃ = 0}`. -/
def sSingVec (k : Type u) [CommRing k] : Fin 27 → k :=
  fun i =>
    if i = idx27 0 0 0 ∨ i = idx27 0 1 1 ∨ i = idx27 0 2 2 ∨
       i = idx27 1 0 0 ∨ i = idx27 1 1 1 ∨ i = idx27 1 2 2 ∨
       i = idx27 2 0 0 ∨ i = idx27 2 1 1 ∨ i = idx27 2 2 2 then 1 else 0

theorem cartanCubic_sSingVec_rat : cartanCubicEval (sSingVec ℚ) = 0 := by
  have h0 : blockMat (sSingVec ℚ) 0 = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [blockMat, sSingVec, idx27]
  have h1 : blockMat (sSingVec ℚ) 1 = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [blockMat, sSingVec, idx27]
  have h2 : blockMat (sSingVec ℚ) 2 = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [blockMat, sSingVec, idx27]
  simp [cartanCubicEval, h0, h1, h2]
  norm_num

/-- The 27 quadratic equations `∇I₃(A, B, C) = 0` (`adj A = BC, adj B = CA, adj C = AB`)
cutting out the 16-dimensional Cayley plane `E₆/P₁ ⊂ ℙ(V(ω₁)) = ℙ²⁶` (Severi variety). -/
def cartanGradVanish {R : Type*} [CommRing R] (v : Fin 27 → R) : Prop :=
  (blockMat v 0).adjugate = blockMat v 1 * blockMat v 2 ∧
  (blockMat v 1).adjugate = blockMat v 2 * blockMat v 0 ∧
  (blockMat v 2).adjugate = blockMat v 0 * blockMat v 1

/-- Concrete rank-1 point `(E₁₁, 0, 0) ∈ V(ω₁) \ {0}` lying on the Cayley plane `E₆/P₁ ⊂ ℙ²⁶`. -/
def cayleySampleVec (k : Type u) [CommRing k] : Fin 27 → k :=
  fun i => if i = idx27 0 0 0 then 1 else 0

theorem cayleySampleVec_ne_zero : cayleySampleVec ℚ ≠ 0 := by
  intro h
  have := congrFun h (idx27 0 0 0)
  simp [cayleySampleVec] at this

theorem cayleySampleVec_gradVanish : cartanGradVanish (cayleySampleVec ℚ) := by
  have h1 : blockMat (cayleySampleVec ℚ) 1 = 0 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [blockMat, cayleySampleVec, idx27]
  have h2 : blockMat (cayleySampleVec ℚ) 2 = 0 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [blockMat, cayleySampleVec, idx27]
  have h0_adj : (blockMat (cayleySampleVec ℚ) 0).adjugate = 0 := by
    ext r c
    rw [Matrix.adjugate_apply]
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.det_fin_three, Matrix.updateRow_apply, blockMat, cayleySampleVec, idx27]
  refine ⟨?_, ?_, ?_⟩
  · rw [h0_adj, h1, Matrix.zero_mul]
  · rw [h1, h2, Matrix.zero_mul, Matrix.adjugate_zero]
  · rw [h2, h1, Matrix.mul_zero, Matrix.adjugate_zero]

/-! ### 3. General Hopf-Ideal Criterion, `SL_d`, Polynomial-Invariant & Stabilizer Subgroups -/

/-- General generator criterion for a Hopf ideal in a commutative Hopf algebra `A`. -/
theorem isHopfIdeal_span {k : Type u} [CommRing k] {A : Type u} [CommRing A] [HopfAlgebra k A]
    (S : Set A)
    (hcounit : ∀ s ∈ S, Coalgebra.counit (R := k) s = 0)
    (hcomul : ∀ s ∈ S,
      Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k (Ideal.span S))
        (Ideal.Quotient.mkₐ k (Ideal.span S)) (Coalgebra.comul (R := k) s) = 0)
    (hantipode : ∀ s ∈ S, HopfAlgebra.antipode k s ∈ Ideal.span S) :
    Ideal.IsHopfIdeal k (Ideal.span S) := by
  let I := Ideal.span S
  have hcoideal : (I.restrictScalars k).IsCoideal := by
    refine ⟨?_, ?_⟩
    · intro x hx
      refine Submodule.span_induction (p := fun x _ => Coalgebra.counit (R := k) x = 0)
        hcounit (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha => by
          change Coalgebra.counit (R := k) (c * a) = 0
          rw [Bialgebra.counit_mul, ha, mul_zero]) hx
    · intro x hx
      let Φ : A →ₐ[k] (A ⧸ I) ⊗[k] (A ⧸ I) :=
        (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ k I)).comp
          (Bialgebra.comulAlgHom k A)
      change Φ x = 0
      refine Submodule.span_induction (p := fun x _ => Φ x = 0)
        hcomul (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha => by
          change Φ (c * a) = 0
          rw [map_mul, ha, mul_zero]) hx
  refine @Ideal.IsHopfIdeal.mk k A _ _ _ I hcoideal ?_
  intro x hx
  refine Submodule.span_induction (p := fun x _ => HopfAlgebra.antipode k x ∈ I)
    hantipode (by rw [map_zero]; exact I.zero_mem)
    (fun a b _ _ ha hb => by rw [map_add]; exact I.add_mem ha hb)
    (fun c a _ ha => by
      change HopfAlgebra.antipode k (c * a) ∈ I
      rw [HopfAlgebra.antipode_mul_antidistrib]
      exact I.mul_mem_right _ ha) hx

/-- Closed subgroup scheme `Spec (G.H ⧸ I)` cut out by any Hopf ideal `I ◁ G.H`. -/
def ClosedSubgroupScheme {k : Type u} [CommRing k] (G : AffineGroupScheme k)
    (I : Ideal G.H) [Ideal.IsHopfIdeal k I] : AffineGroupScheme k where
  H := G.H ⧸ I
  commRing := inferInstance
  hopf := inferInstance

/-- Canonical closed-subgroup inclusion `Spec (G.H ⧸ I) ↪ G`. -/
def closedSubgroupIncl {k : Type u} [CommRing k] (G : AffineGroupScheme k)
    (I : Ideal G.H) [Ideal.IsHopfIdeal k I] :
    GroupSchemeHom (ClosedSubgroupScheme G I) G where
  comap := Bialgebra.Quotient.mkBialgHom I

section SLGroupSchemeSection

variable {k : Type u} [CommRing k]

abbrev MatPoly (k : Type u) [CommRing k] (d : ℕ) := MvPolynomial (Fin d × Fin d) k

def genericMat (k : Type u) [CommRing k] (d : ℕ) : Matrix (Fin d) (Fin d) (MatPoly k d) :=
  Matrix.of fun a b => MvPolynomial.X (a, b)

def slIdeal (k : Type u) [CommRing k] (d : ℕ) : Ideal (MatPoly k d) :=
  Ideal.span {(genericMat k d).det - 1}

/-- Coordinate ring `𝒪(SL_d) = k[X_{ab}] / ⟨det(X) - 1⟩`. -/
def SLCoordRing (k : Type u) [CommRing k] (d : ℕ) : Type u := MatPoly k d ⧸ slIdeal k d

instance (d : ℕ) : CommRing (SLCoordRing k d) :=
  Ideal.Quotient.commRing (slIdeal k d)

instance (d : ℕ) : Algebra k (SLCoordRing k d) :=
  Ideal.Quotient.algebra k

end SLGroupSchemeSection

section SLHopf

variable (k : Type u) [CommRing k]

def slMk (d : ℕ) : MatPoly k d →ₐ[k] SLCoordRing k d :=
  Ideal.Quotient.mkₐ k (slIdeal k d)

def slLift {d : ℕ} {R : Type*} [CommRing R] [Algebra k R]
    (f : MatPoly k d →ₐ[k] R) (hf : ∀ x ∈ slIdeal k d, f x = 0) :
    SLCoordRing k d →ₐ[k] R :=
  Ideal.Quotient.liftₐ (slIdeal k d) f hf

@[simp]
lemma slLift_slMk {d : ℕ} {R : Type*} [CommRing R] [Algebra k R]
    (f : MatPoly k d →ₐ[k] R) (hf : ∀ x ∈ slIdeal k d, f x = 0) (x : MatPoly k d) :
    slLift k f hf (slMk k d x) = f x := rfl

lemma slAlgHom_ext {d : ℕ} {R : Type*} [CommRing R] [Algebra k R]
    {f g : SLCoordRing k d →ₐ[k] R}
    (h : f.comp (slMk k d) = g.comp (slMk k d)) : f = g :=
  Ideal.Quotient.algHom_ext k h

def slMat (d : ℕ) : Matrix (Fin d) (Fin d) (SLCoordRing k d) :=
  (genericMat k d).map (slMk k d).toRingHom

lemma slMat_det (d : ℕ) : (slMat k d).det = 1 := by
  have h1 : (slMat k d).det = slMk k d (genericMat k d).det :=
    (RingHom.map_det (slMk k d).toRingHom (genericMat k d)).symm
  rw [h1]
  exact sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl))

private lemma tmul_one_mul_one_tmul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (a b : A) : a ⊗ₜ[R] b = (a ⊗ₜ[R] (1 : A)) * ((1 : A) ⊗ₜ[R] b) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

def slComulAlgHom (d : ℕ) : SLCoordRing k d →ₐ[k] SLCoordRing k d ⊗[k] SLCoordRing k d :=
  slLift k
    (MvPolynomial.aeval fun p : Fin d × Fin d =>
      ∑ c : Fin d, slMat k d p.1 c ⊗ₜ[k] slMat k d c p.2)
    (by
      intro x hx
      let f : MatPoly k d →ₐ[k] SLCoordRing k d ⊗[k] SLCoordRing k d :=
        MvPolynomial.aeval fun p : Fin d × Fin d =>
          ∑ c : Fin d, slMat k d p.1 c ⊗ₜ[k] slMat k d c p.2
      change f x = 0
      refine Submodule.span_induction (p := fun x _ => f x = 0)
        (by
          rintro _ rfl
          rw [map_sub, map_one]
          have hdet : f (genericMat k d).det = ((genericMat k d).map f.toRingHom).det :=
            RingHom.map_det f.toRingHom (genericMat k d)
          have hmul : (genericMat k d).map f.toRingHom =
              (slMat k d).map (Algebra.TensorProduct.includeLeft : SLCoordRing k d →ₐ[k] _).toRingHom *
              (slMat k d).map (Algebra.TensorProduct.includeRight : SLCoordRing k d →ₐ[k] _).toRingHom := by
            ext a b
            simp only [Matrix.map_apply, Matrix.mul_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
              genericMat, Matrix.of_apply, f, MvPolynomial.aeval_X]
            refine Finset.sum_congr rfl fun j _ => tmul_one_mul_one_tmul (slMat k d a j) (slMat k d j b)
          have hL : ((slMat k d).map (Algebra.TensorProduct.includeLeft : SLCoordRing k d →ₐ[k]
              SLCoordRing k d ⊗[k] SLCoordRing k d).toRingHom).det = 1 := by
            have h1 : ((slMat k d).map (Algebra.TensorProduct.includeLeft : SLCoordRing k d →ₐ[k]
                SLCoordRing k d ⊗[k] SLCoordRing k d).toRingHom).det =
                (Algebra.TensorProduct.includeLeft : SLCoordRing k d →ₐ[k]
                  SLCoordRing k d ⊗[k] SLCoordRing k d) (slMat k d).det :=
              (RingHom.map_det _ _).symm
            rw [h1, slMat_det, map_one]
          have hR : ((slMat k d).map (Algebra.TensorProduct.includeRight : SLCoordRing k d →ₐ[k]
              SLCoordRing k d ⊗[k] SLCoordRing k d).toRingHom).det = 1 := by
            have h1 : ((slMat k d).map (Algebra.TensorProduct.includeRight : SLCoordRing k d →ₐ[k]
                SLCoordRing k d ⊗[k] SLCoordRing k d).toRingHom).det =
                (Algebra.TensorProduct.includeRight : SLCoordRing k d →ₐ[k]
                  SLCoordRing k d ⊗[k] SLCoordRing k d) (slMat k d).det :=
              (RingHom.map_det _ _).symm
            rw [h1, slMat_det, map_one]
          rw [hdet, hmul, Matrix.det_mul, hL, hR, mul_one, sub_self])
        (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha => by change f (c * a) = 0; rw [map_mul, ha, mul_zero]) hx)

def slCounitAlgHom (d : ℕ) : SLCoordRing k d →ₐ[k] k :=
  slLift k
    (MvPolynomial.aeval fun p : Fin d × Fin d => (1 : Matrix (Fin d) (Fin d) k) p.1 p.2)
    (by
      intro x hx
      let f : MatPoly k d →ₐ[k] k :=
        MvPolynomial.aeval fun p : Fin d × Fin d => (1 : Matrix (Fin d) (Fin d) k) p.1 p.2
      change f x = 0
      refine Submodule.span_induction (p := fun x _ => f x = 0)
        (by
          rintro _ rfl
          rw [map_sub, map_one]
          have hdet : f (genericMat k d).det = ((genericMat k d).map f.toRingHom).det :=
            RingHom.map_det f.toRingHom (genericMat k d)
          have h1 : (genericMat k d).map f.toRingHom = 1 := by ext a b; simp [genericMat, f]
          rw [hdet, h1, Matrix.det_one, sub_self])
        (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha => by change f (c * a) = 0; rw [map_mul, ha, mul_zero]) hx)

instance slCoordRingBialgebra (d : ℕ) : Bialgebra k (SLCoordRing k d) :=
  Bialgebra.ofAlgHom (slComulAlgHom k d) (slCounitAlgHom k d)
    (by
      apply slAlgHom_ext k
      apply MvPolynomial.algHom_ext
      rintro ⟨a, b⟩
      simp only [AlgHom.comp_apply, slComulAlgHom, slLift_slMk, MvPolynomial.aeval_X,
        map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.sum_tmul,
        TensorProduct.tmul_sum, slMat, genericMat, Matrix.map_apply, Matrix.of_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => rfl)
    (by
      apply slAlgHom_ext k
      apply MvPolynomial.algHom_ext
      rintro ⟨a, b⟩
      simp only [AlgHom.comp_apply, slComulAlgHom, slCounitAlgHom, slLift_slMk,
        MvPolynomial.aeval_X, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        slMat, genericMat, Matrix.map_apply, Matrix.of_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [Finset.sum_eq_single a]
      · simp [Matrix.one_apply]
      · intro c _ hca; simp [Matrix.one_apply, hca.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha)
    (by
      apply slAlgHom_ext k
      apply MvPolynomial.algHom_ext
      rintro ⟨a, b⟩
      simp only [AlgHom.comp_apply, slComulAlgHom, slCounitAlgHom, slLift_slMk,
        MvPolynomial.aeval_X, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        slMat, genericMat, Matrix.map_apply, Matrix.of_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [Finset.sum_eq_single b]
      · simp [Matrix.one_apply]
      · intro c _ hcb; simp [Matrix.one_apply, hcb]
      · intro hb; exact absurd (Finset.mem_univ b) hb)

def slAntipodeAlgHom (d : ℕ) : SLCoordRing k d →ₐ[k] SLCoordRing k d :=
  slLift k
    (MvPolynomial.aeval fun p : Fin d × Fin d => (slMat k d).adjugate p.1 p.2)
    (by
      intro x hx
      let f : MatPoly k d →ₐ[k] SLCoordRing k d :=
        MvPolynomial.aeval fun p : Fin d × Fin d => (slMat k d).adjugate p.1 p.2
      change f x = 0
      refine Submodule.span_induction (p := fun x _ => f x = 0)
        (by
          rintro _ rfl
          rw [map_sub, map_one]
          have hdet : f (genericMat k d).det = ((genericMat k d).map f.toRingHom).det :=
            RingHom.map_det f.toRingHom (genericMat k d)
          have hmap : (genericMat k d).map f.toRingHom = (slMat k d).adjugate := by
            ext a b; simp [genericMat, f]
          have hdet_adj : (slMat k d).adjugate.det = 1 := by
            have hmul : ((slMat k d) * (slMat k d).adjugate).det = 1 := by
              rw [Matrix.mul_adjugate, slMat_det, one_smul, Matrix.det_one]
            rw [Matrix.det_mul, slMat_det, one_mul] at hmul
            exact hmul
          rw [hdet, hmap, hdet_adj, sub_self])
        (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha => by change f (c * a) = 0; rw [map_mul, ha, mul_zero]) hx)

@[simp]
lemma slComulAlgHom_slMat (d : ℕ) (a b : Fin d) :
    slComulAlgHom k d (slMat k d a b) = ∑ c : Fin d, slMat k d a c ⊗ₜ[k] slMat k d c b := by
  change slLift k _ _ (slMk k d (MvPolynomial.X (a, b))) = _
  rw [slLift_slMk, MvPolynomial.aeval_X]

@[simp]
lemma slCounitAlgHom_slMat (d : ℕ) (a b : Fin d) :
    slCounitAlgHom k d (slMat k d a b) = (1 : Matrix (Fin d) (Fin d) k) a b := by
  change slLift k _ _ (slMk k d (MvPolynomial.X (a, b))) = _
  rw [slLift_slMk, MvPolynomial.aeval_X]

@[simp]
lemma slAntipodeAlgHom_slMat (d : ℕ) (a b : Fin d) :
    slAntipodeAlgHom k d (slMat k d a b) = (slMat k d).adjugate a b := by
  change slLift k _ _ (slMk k d (MvPolynomial.X (a, b))) = _
  rw [slLift_slMk, MvPolynomial.aeval_X]

instance slCoordRingHopfAlgebra (d : ℕ) : HopfAlgebra k (SLCoordRing k d) :=
  HopfAlgebra.ofAlgHom (slAntipodeAlgHom k d)
    (by
      apply slAlgHom_ext k
      apply MvPolynomial.algHom_ext
      rintro ⟨a, b⟩
      change (Algebra.TensorProduct.lift (slAntipodeAlgHom k d) (AlgHom.id k _) fun _ => Commute.all _)
          (slComulAlgHom k d (slMat k d a b)) =
        algebraMap k _ (slCounitAlgHom k d (slMat k d a b))
      rw [slComulAlgHom_slMat, slCounitAlgHom_slMat, map_sum]
      have hmul := congrFun (congrFun (Matrix.adjugate_mul (slMat k d)) a) b
      rw [slMat_det, one_smul] at hmul
      calc ∑ c : Fin d, (Algebra.TensorProduct.lift (slAntipodeAlgHom k d) (AlgHom.id k _) fun _ => Commute.all _)
              (slMat k d a c ⊗ₜ[k] slMat k d c b)
          = ∑ c : Fin d, (slMat k d).adjugate a c * slMat k d c b := by
              refine Finset.sum_congr rfl fun c _ => ?_
              change slAntipodeAlgHom k d (slMat k d a c) * slMat k d c b = _
              rw [slAntipodeAlgHom_slMat]
        _ = (1 : Matrix (Fin d) (Fin d) (SLCoordRing k d)) a b := hmul
        _ = algebraMap k (SLCoordRing k d) ((1 : Matrix (Fin d) (Fin d) k) a b) := by
              by_cases hab : a = b <;> simp [Matrix.one_apply, hab])
    (by
      apply slAlgHom_ext k
      apply MvPolynomial.algHom_ext
      rintro ⟨a, b⟩
      change (Algebra.TensorProduct.lift (AlgHom.id k _) (slAntipodeAlgHom k d) fun _ _ => Commute.all _ _)
          (slComulAlgHom k d (slMat k d a b)) =
        algebraMap k _ (slCounitAlgHom k d (slMat k d a b))
      rw [slComulAlgHom_slMat, slCounitAlgHom_slMat, map_sum]
      have hmul := congrFun (congrFun (Matrix.mul_adjugate (slMat k d)) a) b
      rw [slMat_det, one_smul] at hmul
      calc ∑ c : Fin d, (Algebra.TensorProduct.lift (AlgHom.id k _) (slAntipodeAlgHom k d) fun _ _ => Commute.all _ _)
              (slMat k d a c ⊗ₜ[k] slMat k d c b)
          = ∑ c : Fin d, slMat k d a c * (slMat k d).adjugate c b := by
              refine Finset.sum_congr rfl fun c _ => ?_
              change slMat k d a c * slAntipodeAlgHom k d (slMat k d c b) = _
              rw [slAntipodeAlgHom_slMat]
        _ = (1 : Matrix (Fin d) (Fin d) (SLCoordRing k d)) a b := hmul
        _ = algebraMap k (SLCoordRing k d) ((1 : Matrix (Fin d) (Fin d) k) a b) := by
              by_cases hab : a = b <;> simp [Matrix.one_apply, hab])

/-- Genuine affine group scheme `SL_d` over `k`. -/
def SLGroupScheme (d : ℕ) : AffineGroupScheme k where
  H := SLCoordRing k d
  commRing := inferInstance
  hopf := inferInstance

/-- Tautological `d`-dimensional representation of `SL_d`. -/
def slStdRep (d : ℕ) : AlgebraicRep (SLGroupScheme k d) d where
  mat := slMat k d
  comul_mat a b := slComulAlgHom_slMat k d a b
  counit_mat a b := slCounitAlgHom_slMat k d a b

end SLHopf

/-! ### 4. General Polynomial-Invariant & Vector-Stabilizer Hopf Ideals -> `E₆` and `F₄` -/

section PolyAndStabHopfIdeals

variable {k : Type u} [CommRing k]

/-- Linear substitution of a `d × d` matrix `M` over a `k`-algebra `R` into a polynomial
`P ∈ k[T₀, ..., T_{d-1}]`, producing `P(M · T) ∈ R[T₀, ..., T_{d-1}]`. -/
def matSubst {d : ℕ} {R : Type*} [CommRing R] [Algebra k R]
    (M : Matrix (Fin d) (Fin d) R) : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin d) R :=
  MvPolynomial.aeval fun i : Fin d =>
    ∑ j : Fin d, MvPolynomial.C (M i j) * MvPolynomial.X j

/-- Linear substitution `T ↦ M · T` directly as an `R`-algebra endomorphism of `R[T]`. -/
def matSubstEnd {d : ℕ} {R : Type*} [CommRing R] [Algebra k R]
    (M : Matrix (Fin d) (Fin d) R) : MvPolynomial (Fin d) R →ₐ[R] MvPolynomial (Fin d) R :=
  MvPolynomial.aeval fun i : Fin d =>
    ∑ j : Fin d, MvPolynomial.C (M i j) * MvPolynomial.X j

lemma matSubst_one {d : ℕ} {R : Type*} [CommRing R] [Algebra k R] (P : MvPolynomial (Fin d) k) :
    matSubst (k := k) (1 : Matrix (Fin d) (Fin d) R) P = MvPolynomial.map (algebraMap k R) P := by
  have h : matSubst (k := k) (1 : Matrix (Fin d) (Fin d) R) =
      MvPolynomial.mapAlgHom (Algebra.ofId k R) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [matSubst, MvPolynomial.aeval_X, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X]
    rw [Finset.sum_eq_single i]
    · simp [Matrix.one_apply]
    · intro j _ hji; simp [Matrix.one_apply, hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact congrArg (fun φ => φ P) h

lemma map_matSubst {d : ℕ} {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (M : Matrix (Fin d) (Fin d) R) (P : MvPolynomial (Fin d) k) :
    MvPolynomial.map φ.toRingHom (matSubst (k := k) M P) =
      matSubst (k := k) (M.map φ.toRingHom) P := by
  have h : (MvPolynomial.mapAlgHom φ).comp (matSubst (k := k) M) =
      matSubst (k := k) (M.map φ.toRingHom) := by
    apply MvPolynomial.algHom_ext; intro i
    simp [matSubst, MvPolynomial.mapAlgHom_apply, map_sum, map_mul, Matrix.map_apply]
  exact congrArg (fun ψ => ψ P) h

lemma matSubst_mul {d : ℕ} {R : Type*} [CommRing R] [Algebra k R]
    (M₁ M₂ : Matrix (Fin d) (Fin d) R) (P : MvPolynomial (Fin d) k) :
    matSubst (k := k) (M₁ * M₂) P =
      matSubstEnd (k := k) M₂ (matSubst (k := k) M₁ P) := by
  have h : matSubst (k := k) (M₁ * M₂) =
      ((matSubstEnd (k := k) M₂).restrictScalars k).comp (matSubst (k := k) M₁) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, matSubst, matSubstEnd,
      MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.aeval_C, Matrix.mul_apply,
      Algebra.algebraMap_eq_smul_one, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, mul_one, mul_assoc]
  exact congrArg (fun ψ => ψ P) h

lemma matSubstEnd_map {d : ℕ} {R : Type*} [CommRing R] [Algebra k R]
    (M : Matrix (Fin d) (Fin d) R) (P : MvPolynomial (Fin d) k) :
    matSubstEnd (k := k) M (MvPolynomial.map (algebraMap k R) P) =
      matSubst (k := k) M P := by
  have h : ((matSubstEnd (k := k) M).restrictScalars k).comp
      (MvPolynomial.mapAlgHom (Algebra.ofId k R)) = matSubst (k := k) M := by
    apply MvPolynomial.algHom_ext; intro i
    simp [matSubst, matSubstEnd, MvPolynomial.mapAlgHom_apply]
  exact congrArg (fun ψ => ψ P) h

/-- Polynomial-invariance ideal `polyInvIdeal W P ◁ G.H` cutting out `{g ∈ G | P(W(g) · T) = P(T)}`. -/
def polyInvGens {G : AffineGroupScheme k} {d : ℕ} (W : AlgebraicRep G d)
    (P : MvPolynomial (Fin d) k) : Set G.H :=
  Set.range fun α : Fin d →₀ ℕ =>
    (matSubst (k := k) W.mat P - MvPolynomial.map (algebraMap k G.H) P).coeff α

def polyInvIdeal {G : AffineGroupScheme k} {d : ℕ} (W : AlgebraicRep G d)
    (P : MvPolynomial (Fin d) k) : Ideal G.H :=
  Ideal.span (polyInvGens W P)

/-- **GENERAL PROVED HOPF-IDEAL THEOREM:** for ANY affine group scheme `G`, ANY rank-`d`
representation `W`, and ANY polynomial `P ∈ k[T₀, ..., T_{d-1}]`, the stabilizer
`{g ∈ G | P(W(g) · T) = P(T)}` is cut out by a Hopf ideal `polyInvIdeal W P ◁ G.H`! -/
theorem polyInvIdeal_isHopfIdeal {G : AffineGroupScheme k} {d : ℕ}
    (W : AlgebraicRep G d) (P : MvPolynomial (Fin d) k) :
    Ideal.IsHopfIdeal k (polyInvIdeal W P) := by
  let I := polyInvIdeal W P
  let Q := matSubst (k := k) W.mat P - MvPolynomial.map (algebraMap k G.H) P
  apply isHopfIdeal_span (polyInvGens W P)
  · rintro _ ⟨α, rfl⟩
    let ε := Bialgebra.counitAlgHom k G.H
    have hmap : MvPolynomial.map ε.toRingHom Q = 0 := by
      rw [map_sub, map_matSubst ε W.mat P]
      have hW1 : W.mat.map ε.toRingHom = 1 := by ext i j; exact W.counit_mat i j
      rw [hW1, matSubst_one, MvPolynomial.map_map]
      have hcomp : ε.toRingHom.comp (algebraMap k G.H) = RingHom.id k := by
        ext c; exact ε.commutes c
      rw [hcomp, MvPolynomial.map_id]
      change MvPolynomial.map (RingHom.id k) P - P = 0
      rw [MvPolynomial.map_id, sub_self]
    have hc := congrArg (fun f : MvPolynomial (Fin d) _ => f.coeff α) hmap
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at hc
    exact hc
  · let π := Ideal.Quotient.mkₐ k I
    let Φ : G.H →ₐ[k] (G.H ⧸ I) ⊗[k] (G.H ⧸ I) :=
      (Algebra.TensorProduct.map π π).comp (Bialgebra.comulAlgHom k G.H)
    let ιL : G.H →ₐ[k] (G.H ⧸ I) ⊗[k] (G.H ⧸ I) := Algebra.TensorProduct.includeLeft.comp π
    let ιR : G.H →ₐ[k] (G.H ⧸ I) ⊗[k] (G.H ⧸ I) := Algebra.TensorProduct.includeRight.comp π
    let W₁ := W.mat.map ιL.toRingHom
    let W₂ := W.mat.map ιR.toRingHom
    have hΦW : W.mat.map Φ.toRingHom = W₁ * W₂ := by
      ext i j
      change (Algebra.TensorProduct.map π π) (Coalgebra.comul (R := k) (W.mat i j)) =
        ∑ c : Fin d, W₁ i c * W₂ c j
      rw [W.comul_mat i j, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      change π (W.mat i c) ⊗ₜ[k] π (W.mat c j) = (π (W.mat i c) ⊗ₜ[k] 1) * (1 ⊗ₜ[k] π (W.mat c j))
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have hQπ : ∀ α : Fin d →₀ ℕ, π (Q.coeff α) = 0 := fun α =>
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨α, rfl⟩)
    have hinv_of_comp : ∀ (f : (G.H ⧸ I) →ₐ[k] (G.H ⧸ I) ⊗[k] (G.H ⧸ I)),
        matSubst (k := k) (W.mat.map (f.comp π).toRingHom) P = MvPolynomial.map (algebraMap k _) P := by
      intro f
      have h0 : MvPolynomial.map (f.comp π).toRingHom Q = 0 := by
        ext α
        rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
        change f (π (Q.coeff α)) = 0
        rw [hQπ α, map_zero]
      rw [map_sub, map_matSubst (f.comp π) W.mat P, MvPolynomial.map_map] at h0
      have hcomp : (f.comp π).toRingHom.comp (algebraMap k G.H) = algebraMap k _ := by
        ext c; exact (f.comp π).commutes c
      rw [hcomp] at h0
      exact sub_eq_zero.mp h0
    have hinvL : matSubst (k := k) W₁ P = MvPolynomial.map (algebraMap k _) P :=
      hinv_of_comp Algebra.TensorProduct.includeLeft
    have hinvR : matSubst (k := k) W₂ P = MvPolynomial.map (algebraMap k _) P :=
      hinv_of_comp Algebra.TensorProduct.includeRight
    rintro _ ⟨α, rfl⟩
    have hmap : MvPolynomial.map Φ.toRingHom Q = 0 := by
      rw [map_sub, map_matSubst Φ W.mat P, hΦW, matSubst_mul, hinvL, matSubstEnd_map, hinvR,
        MvPolynomial.map_map]
      have hcomp : Φ.toRingHom.comp (algebraMap k G.H) = algebraMap k _ := by
        ext c; exact Φ.commutes c
      rw [hcomp, sub_self]
    have hc := congrArg (fun f : MvPolynomial (Fin d) _ => f.coeff α) hmap
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at hc
    exact hc
  · let π := Ideal.Quotient.mkₐ k I
    let S_alg : G.H →ₐ[k] G.H :=
      { toFun := HopfAlgebra.antipode k
        map_one' := HopfAlgebra.antipode_one
        map_mul' := fun x y => by rw [HopfAlgebra.antipode_mul_antidistrib, mul_comm]
        map_zero' := map_zero _
        map_add' := map_add _
        commutes' := fun c => by rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one] }
    let ψ : G.H →ₐ[k] G.H ⧸ I := π.comp S_alg
    have hW_mul_S : W.mat * W.mat.map S_alg.toRingHom = 1 := by
      ext u v
      have h := congrArg (fun f : G.H →ₗ[k] G.H => f (W.mat u v))
        (HopfAlgebra.mul_antipode_lTensor_comul (R := k) (A := G.H))
      simp only [LinearMap.comp_apply, W.comul_mat u v, map_sum, LinearMap.lTensor_tmul,
        LinearMap.mul'_apply, Algebra.linearMap_apply, W.counit_mat u v] at h
      calc (W.mat * W.mat.map S_alg.toRingHom) u v
          = ∑ c : Fin d, W.mat u c * HopfAlgebra.antipode k (W.mat c v) := rfl
        _ = algebraMap k G.H ((1 : Matrix (Fin d) (Fin d) k) u v) := h
        _ = (1 : Matrix (Fin d) (Fin d) G.H) u v := by by_cases huv : u = v <;> simp [Matrix.one_apply, huv]
    let W₀ := W.mat.map π.toRingHom
    let WS₀ := W.mat.map ψ.toRingHom
    have hmul0 : W₀ * WS₀ = 1 := by
      have h1 : W₀ * WS₀ = (W.mat * W.mat.map S_alg.toRingHom).map π.toRingHom := by
        rw [Matrix.map_mul, Matrix.map_map]; rfl
      rw [h1, hW_mul_S, Matrix.map_one _ (map_zero _) (map_one _)]
    have hinv0 : matSubst (k := k) W₀ P = MvPolynomial.map (algebraMap k _) P := by
      have h0 : MvPolynomial.map π.toRingHom Q = 0 := by
        ext α
        rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨α, rfl⟩)
      rw [map_sub, map_matSubst π W.mat P, MvPolynomial.map_map] at h0
      have hcomp : π.toRingHom.comp (algebraMap k G.H) = algebraMap k _ := by
        ext c; exact π.commutes c
      rw [hcomp] at h0
      exact sub_eq_zero.mp h0
    have hinvS : matSubst (k := k) WS₀ P = MvPolynomial.map (algebraMap k _) P := by
      have h1 := matSubst_mul (k := k) W₀ WS₀ P
      rw [hmul0, matSubst_one, hinv0, matSubstEnd_map] at h1
      exact h1.symm
    rintro _ ⟨α, rfl⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hmap : MvPolynomial.map ψ.toRingHom Q = 0 := by
      rw [map_sub, map_matSubst ψ W.mat P, hinvS, MvPolynomial.map_map]
      have hcomp : ψ.toRingHom.comp (algebraMap k G.H) = algebraMap k _ := by
        ext c; exact ψ.commutes c
      rw [hcomp, sub_self]
    have hc := congrArg (fun f : MvPolynomial (Fin d) _ => f.coeff α) hmap
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at hc
    exact hc

/-- Vector-stabilizer Hopf ideal `vecStabIdeal W v ◁ G.H` cutting out `{g ∈ G | W(g) · v = v}`. -/
def vecStabGens {G : AffineGroupScheme k} {d : ℕ} (W : AlgebraicRep G d) (v : Fin d → k) : Set G.H :=
  Set.range fun i : Fin d =>
    (∑ j : Fin d, W.mat i j * algebraMap k G.H (v j)) - algebraMap k G.H (v i)

def vecStabIdeal {G : AffineGroupScheme k} {d : ℕ} (W : AlgebraicRep G d) (v : Fin d → k) :
    Ideal G.H :=
  Ideal.span (vecStabGens W v)

/-- **GENERAL PROVED VECTOR-STABILIZER HOPF-IDEAL THEOREM:** `{g ∈ G | W(g) · v = v}` is cut out
by a Hopf ideal `vecStabIdeal W v ◁ G.H`! -/
theorem vecStabIdeal_isHopfIdeal {G : AffineGroupScheme k} {d : ℕ}
    (W : AlgebraicRep G d) (v : Fin d → k) :
    Ideal.IsHopfIdeal k (vecStabIdeal W v) := by
  let I := vecStabIdeal W v
  apply isHopfIdeal_span (vecStabGens W v)
  · rintro _ ⟨i, rfl⟩
    let ε := Bialgebra.counitAlgHom k G.H
    change ε ((∑ j : Fin d, W.mat i j * algebraMap k G.H (v j)) - algebraMap k G.H (v i)) = 0
    simp only [map_sub, map_sum, map_mul, AlgHom.commutes]
    have hsum : (∑ j : Fin d, ε (W.mat i j) * v j) = v i := by
      rw [Finset.sum_eq_single i]
      · have h : ε (W.mat i i) = 1 := by
          change Coalgebra.counit (R := k) (W.mat i i) = 1
          rw [W.counit_mat i i]; simp
        rw [h, one_mul]
      · intro j _ hji
        have h : ε (W.mat i j) = 0 := by
          change Coalgebra.counit (R := k) (W.mat i j) = 0
          rw [W.counit_mat i j]; simp [hji.symm]
        rw [h, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact sub_eq_zero.mpr hsum
  · let π := Ideal.Quotient.mkₐ k I
    let Φ : G.H →ₐ[k] (G.H ⧸ I) ⊗[k] (G.H ⧸ I) :=
      (Algebra.TensorProduct.map π π).comp (Bialgebra.comulAlgHom k G.H)
    let ιL : G.H →ₐ[k] (G.H ⧸ I) ⊗[k] (G.H ⧸ I) := Algebra.TensorProduct.includeLeft.comp π
    let ιR : G.H →ₐ[k] (G.H ⧸ I) ⊗[k] (G.H ⧸ I) := Algebra.TensorProduct.includeRight.comp π
    have hrelL : ∀ i : Fin d, ∑ j : Fin d, ιL (W.mat i j) * algebraMap k _ (v j) = algebraMap k _ (v i) := by
      intro i
      have h0 : π ((∑ j : Fin d, W.mat i j * algebraMap k G.H (v j)) - algebraMap k G.H (v i)) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨i, rfl⟩)
      have h1 := congrArg (Algebra.TensorProduct.includeLeft :
        (G.H ⧸ I) →ₐ[k] (G.H ⧸ I) ⊗[k] (G.H ⧸ I)) h0
      simp only [map_sub, map_sum, map_mul, map_zero] at h1
      have hc : ∀ c : k, (Algebra.TensorProduct.includeLeft :
          (G.H ⧸ I) →ₐ[k] (G.H ⧸ I) ⊗[k] (G.H ⧸ I)) (π (algebraMap k G.H c)) =
          algebraMap k ((G.H ⧸ I) ⊗[k] (G.H ⧸ I)) c := fun c => ιL.commutes c
      simpa [ιL, hc] using sub_eq_zero.mp h1
    have hrelR : ∀ i : Fin d, ∑ j : Fin d, ιR (W.mat i j) * algebraMap k _ (v j) = algebraMap k _ (v i) := by
      intro i
      have h0 : π ((∑ j : Fin d, W.mat i j * algebraMap k G.H (v j)) - algebraMap k G.H (v i)) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨i, rfl⟩)
      have h1 := congrArg (Algebra.TensorProduct.includeRight :
        (G.H ⧸ I) →ₐ[k] (G.H ⧸ I) ⊗[k] (G.H ⧸ I)) h0
      simp only [map_sub, map_sum, map_mul, map_zero] at h1
      have hc : ∀ c : k, (Algebra.TensorProduct.includeRight :
          (G.H ⧸ I) →ₐ[k] (G.H ⧸ I) ⊗[k] (G.H ⧸ I)) (π (algebraMap k G.H c)) =
          algebraMap k ((G.H ⧸ I) ⊗[k] (G.H ⧸ I)) c := fun c => ιR.commutes c
      simpa [ιR, hc] using sub_eq_zero.mp h1
    rintro _ ⟨i, rfl⟩
    change Φ ((∑ j : Fin d, W.mat i j * algebraMap k G.H (v j)) - algebraMap k G.H (v i)) = 0
    simp only [map_sub, map_sum, map_mul, Φ.commutes]
    have hΦW : ∀ a b : Fin d, Φ (W.mat a b) = ∑ c : Fin d, ιL (W.mat a c) * ιR (W.mat c b) := by
      intro a b
      change (Algebra.TensorProduct.map π π) (Coalgebra.comul (R := k) (W.mat a b)) = _
      rw [W.comul_mat a b, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      change π (W.mat a c) ⊗ₜ[k] π (W.mat c b) = (π (W.mat a c) ⊗ₜ[k] 1) * (1 ⊗ₜ[k] π (W.mat c b))
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    simp_rw [hΦW, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ c : Fin d,
        ∑ j : Fin d, ιL (W.mat i c) * ιR (W.mat c j) * algebraMap k _ (v j) =
        ιL (W.mat i c) * algebraMap k _ (v c) := by
      intro c
      calc ∑ j : Fin d, ιL (W.mat i c) * ιR (W.mat c j) * algebraMap k _ (v j)
          = ιL (W.mat i c) * ∑ j : Fin d, ιR (W.mat c j) * algebraMap k _ (v j) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ιL (W.mat i c) * algebraMap k _ (v c) := by rw [hrelR c]
    simp_rw [hinner]
    rw [hrelL i, sub_self]
  · let π := Ideal.Quotient.mkₐ k I
    have hS_alg : ∀ x y : G.H, HopfAlgebra.antipode k (x * y) =
        HopfAlgebra.antipode k x * HopfAlgebra.antipode k y := fun x y => by
      rw [HopfAlgebra.antipode_mul_antidistrib, mul_comm]
    have hS_const : ∀ c : k, HopfAlgebra.antipode k (algebraMap k G.H c) = algebraMap k G.H c := fun c => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one]
    have hSmul : ∀ a b : Fin d,
        ∑ c : Fin d, π (HopfAlgebra.antipode k (W.mat a c)) * π (W.mat c b) =
        (1 : Matrix (Fin d) (Fin d) (G.H ⧸ I)) a b := by
      intro a b
      have h := congrArg (fun f : G.H →ₗ[k] G.H => π (f (W.mat a b)))
        (HopfAlgebra.mul_antipode_rTensor_comul (R := k) (A := G.H))
      simp only [LinearMap.comp_apply, W.comul_mat a b, map_sum, LinearMap.rTensor_tmul,
        LinearMap.mul'_apply, Algebra.linearMap_apply, W.counit_mat a b, map_mul, π.commutes] at h
      calc ∑ c : Fin d, π (HopfAlgebra.antipode k (W.mat a c)) * π (W.mat c b)
          = algebraMap k (G.H ⧸ I) ((1 : Matrix (Fin d) (Fin d) k) a b) := h
        _ = (1 : Matrix (Fin d) (Fin d) (G.H ⧸ I)) a b := by
              by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    have hrel0 : ∀ c : Fin d, ∑ j : Fin d, π (W.mat c j) * algebraMap k (G.H ⧸ I) (v j) =
        algebraMap k (G.H ⧸ I) (v c) := by
      intro c
      have h0 : π ((∑ j : Fin d, W.mat c j * algebraMap k G.H (v j)) - algebraMap k G.H (v c)) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨c, rfl⟩)
      simp only [map_sub, map_sum, map_mul, π.commutes] at h0
      exact sub_eq_zero.mp h0
    rintro _ ⟨i, rfl⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π (HopfAlgebra.antipode k ((∑ j : Fin d, W.mat i j * algebraMap k G.H (v j)) - algebraMap k G.H (v i))) = 0
    simp only [map_sub, map_sum, hS_alg, hS_const, map_mul, π.commutes]
    have hstep : ∑ c : Fin d, π (HopfAlgebra.antipode k (W.mat i c)) * algebraMap k (G.H ⧸ I) (v c) =
        algebraMap k (G.H ⧸ I) (v i) := by
      calc ∑ c : Fin d, π (HopfAlgebra.antipode k (W.mat i c)) * algebraMap k (G.H ⧸ I) (v c)
          = ∑ c : Fin d, π (HopfAlgebra.antipode k (W.mat i c)) *
              (∑ j : Fin d, π (W.mat c j) * algebraMap k (G.H ⧸ I) (v j)) := by
                refine Finset.sum_congr rfl fun c _ => by rw [hrel0 c]
        _ = ∑ j : Fin d, (∑ c : Fin d, π (HopfAlgebra.antipode k (W.mat i c)) * π (W.mat c j)) *
              algebraMap k (G.H ⧸ I) (v j) := by
                simp_rw [Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => by ring
        _ = ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) (G.H ⧸ I)) i j * algebraMap k (G.H ⧸ I) (v j) := by
                refine Finset.sum_congr rfl fun j _ => by rw [hSmul i j]
        _ = algebraMap k (G.H ⧸ I) (v i) := by
                rw [Finset.sum_eq_single i]
                · simp [Matrix.one_apply]
                · intro j _ hji; simp [Matrix.one_apply, hji.symm]
                · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hstep, sub_self]

/-- The stabilizer of the Cartan cubic inside SL₂₇. The designation
E₆ is the intended interpretation. This definition supplies no comparison
with a Chevalley construction over arbitrary commutative rings. -/
def E6GroupScheme (k : Type u) [CommRing k] : AffineGroupScheme k :=
  letI := polyInvIdeal_isHopfIdeal (slStdRep k 27) (cartanCubicPoly k)
  ClosedSubgroupScheme (SLGroupScheme k 27) (polyInvIdeal (slStdRep k 27) (cartanCubicPoly k))

/-- Canonical closed immersion `E₆ ↪ SL₂₇`. -/
def e6ToSL27 (k : Type u) [CommRing k] : GroupSchemeHom (E6GroupScheme k) (SLGroupScheme k 27) :=
  letI := polyInvIdeal_isHopfIdeal (slStdRep k 27) (cartanCubicPoly k)
  closedSubgroupIncl (SLGroupScheme k 27) (polyInvIdeal (slStdRep k 27) (cartanCubicPoly k))

/-- The restriction of the standard 27-dimensional representation to the stabilizer. -/
def e6MinusculeRep (k : Type u) [CommRing k] : AlgebraicRep (E6GroupScheme k) 27 :=
  (slStdRep k 27).restrict (e6ToSL27 k)

/-- **Genuine Affine Group Scheme `F₄` over `k`**: the closed subgroup scheme of `E₆`
stabilizing the non-degenerate Cartan-cubic vector `s₀ = (I₃, 0, 0)` (Proposition 4.1 of the paper). -/
def F4GroupScheme (k : Type u) [CommRing k] : AffineGroupScheme k :=
  letI := vecStabIdeal_isHopfIdeal (e6MinusculeRep k) (s0Vec k)
  ClosedSubgroupScheme (E6GroupScheme k) (vecStabIdeal (e6MinusculeRep k) (s0Vec k))

/-- Canonical closed immersion `F₄ ↪ E₆`. -/
def f4ToE6 (k : Type u) [CommRing k] : GroupSchemeHom (F4GroupScheme k) (E6GroupScheme k) :=
  letI := vecStabIdeal_isHopfIdeal (e6MinusculeRep k) (s0Vec k)
  closedSubgroupIncl (E6GroupScheme k) (vecStabIdeal (e6MinusculeRep k) (s0Vec k))

/-! ### 5. Concrete Compiled `ℚ`-Points of `E₆` and `F₄` via `SL₃ × SL₃ × SL₃ ⊂ E₆` -/

/-- The `SL₃ × SL₃ × SL₃` linear action on `V(ω₁) = M₃(k) ⊕ M₃(k) ⊕ M₃(k)`:
`(g₁, g₂, g₃) · (A, B, C) = (g₁ A g₂⁻¹, g₂ B g₃⁻¹, g₃ C g₁⁻¹)`. -/
def sl3TripleAction {R : Type*} [CommRing R]
    (g1 g2 g3 g1i g2i g3i : Matrix (Fin 3) (Fin 3) R) (v : Fin 27 → R) : Fin 27 → R :=
  fun k =>
    let b : Fin 3 := ⟨k.1 / 9, by omega⟩
    let r : Fin 3 := ⟨(k.1 % 9) / 3, by omega⟩
    let c : Fin 3 := ⟨k.1 % 3, by omega⟩
    match b with
    | ⟨0, _⟩ => (g1 * blockMat v 0 * g2i) r c
    | ⟨1, _⟩ => (g2 * blockMat v 1 * g3i) r c
    | ⟨2, _⟩ => (g3 * blockMat v 2 * g1i) r c

/-- **Proved concrete `E₆(R)`-invariance:** any triple `(g₁, g₂, g₃) ∈ SL₃(R)³` preserves
the Cartan cubic form `I₃(A, B, C) = det A + det B + det C - tr(ABC)` for ALL `v : Fin 27 → R`! -/
theorem sl3TripleAction_preserves_cartanCubic {R : Type*} [CommRing R]
    (g1 g2 g3 g1i g2i g3i : Matrix (Fin 3) (Fin 3) R)
    (h1d : g1.det = 1) (h2d : g2.det = 1) (h3d : g3.det = 1)
    (h1i : g1i * g1 = 1) (h2i : g2i * g2 = 1) (h3i : g3i * g3 = 1)
    (h1d' : g1i.det = 1) (h2d' : g2i.det = 1) (h3d' : g3i.det = 1)
    (v : Fin 27 → R) :
    cartanCubicEval (sl3TripleAction g1 g2 g3 g1i g2i g3i v) = cartanCubicEval v := by
  have hb0 : blockMat (sl3TripleAction g1 g2 g3 g1i g2i g3i v) 0 = g1 * blockMat v 0 * g2i := by
    ext r c; fin_cases r <;> fin_cases c <;> rfl
  have hb1 : blockMat (sl3TripleAction g1 g2 g3 g1i g2i g3i v) 1 = g2 * blockMat v 1 * g3i := by
    ext r c; fin_cases r <;> fin_cases c <;> rfl
  have hb2 : blockMat (sl3TripleAction g1 g2 g3 g1i g2i g3i v) 2 = g3 * blockMat v 2 * g1i := by
    ext r c; fin_cases r <;> fin_cases c <;> rfl
  rw [cartanCubicEval, cartanCubicEval, hb0, hb1, hb2]
  have hd0 : (g1 * blockMat v 0 * g2i).det = (blockMat v 0).det := by
    rw [Matrix.det_mul, Matrix.det_mul, h1d, h2d', one_mul, mul_one]
  have hd1 : (g2 * blockMat v 1 * g3i).det = (blockMat v 1).det := by
    rw [Matrix.det_mul, Matrix.det_mul, h2d, h3d', one_mul, mul_one]
  have hd2 : (g3 * blockMat v 2 * g1i).det = (blockMat v 2).det := by
    rw [Matrix.det_mul, Matrix.det_mul, h3d, h1d', one_mul, mul_one]
  have htr : ((g1 * blockMat v 0 * g2i) * (g2 * blockMat v 1 * g3i) *
      (g3 * blockMat v 2 * g1i)).trace =
      (blockMat v 0 * blockMat v 1 * blockMat v 2).trace := by
    have hprod : (g1 * blockMat v 0 * g2i) * (g2 * blockMat v 1 * g3i) *
        (g3 * blockMat v 2 * g1i) =
        g1 * (blockMat v 0 * blockMat v 1 * blockMat v 2) * g1i := by
      calc (g1 * blockMat v 0 * g2i) * (g2 * blockMat v 1 * g3i) * (g3 * blockMat v 2 * g1i)
          = g1 * blockMat v 0 * (g2i * g2) * blockMat v 1 * (g3i * g3) * blockMat v 2 * g1i := by
              simp only [Matrix.mul_assoc]
        _ = g1 * (blockMat v 0 * blockMat v 1 * blockMat v 2) * g1i := by
              rw [h2i, h3i]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hprod, Matrix.trace_mul_cycle, h1i, Matrix.one_mul]
  rw [hd0, hd1, hd2, htr]

/-- Concrete nontrivial element of `F₄(ℚ) ⊂ E₆(ℚ)`: `(g, g, 1)` with `g = diag(2, 1/2, 1)`. -/
def f4SampleG : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![(2 : ℚ), (1 / 2 : ℚ), (1 : ℚ)]
def f4SampleGInv : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![(1 / 2 : ℚ), (2 : ℚ), (1 : ℚ)]

theorem f4Sample_preserves_cartanCubic (v : Fin 27 → ℚ) :
    cartanCubicEval (sl3TripleAction f4SampleG f4SampleG 1 f4SampleGInv f4SampleGInv 1 v) =
      cartanCubicEval v := by
  apply sl3TripleAction_preserves_cartanCubic
  · simp [f4SampleG, Matrix.det_diagonal, Fin.prod_univ_three]
  · simp [f4SampleG, Matrix.det_diagonal, Fin.prod_univ_three]
  · exact Matrix.det_one
  · ext i j; fin_cases i <;> fin_cases j <;> simp [f4SampleG, f4SampleGInv]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [f4SampleG, f4SampleGInv]
  · exact Matrix.one_mul 1
  · simp [f4SampleGInv, Matrix.det_diagonal, Fin.prod_univ_three]
  · simp [f4SampleGInv, Matrix.det_diagonal, Fin.prod_univ_three]
  · exact Matrix.det_one

theorem f4Sample_fixes_s0 :
    sl3TripleAction f4SampleG f4SampleG 1 f4SampleGInv f4SampleGInv 1 (s0Vec ℚ) = s0Vec ℚ := by
  funext k
  have h0 : f4SampleG * blockMat (s0Vec ℚ) 0 * f4SampleGInv = 1 := by
    rw [blockMat_s0Vec_0, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [f4SampleG, f4SampleGInv]
  have h1 : f4SampleG * blockMat (s0Vec ℚ) 1 * 1 = 0 := by
    rw [blockMat_s0Vec_1, Matrix.mul_zero, Matrix.zero_mul]
  have h2 : blockMat (s0Vec ℚ) 2 * f4SampleGInv = 0 := by
    rw [blockMat_s0Vec_2, Matrix.zero_mul]
  fin_cases k <;>
    simp [sl3TripleAction, h0, h1, h2, s0Vec, idx27]

end PolyAndStabHopfIdeals

/-! ### 6. the paper Geometric Objects: `E₆/P₂`, `E₆/P₁`, `E₆/P_{1,2}`, `F₄/P₁`, `𝒮^λ`, `T̃_X` -/

/-- Data-only geometric setup for the paper over a field `k` (zero theorems in structure fields;
every geometric/derived property is stated externally as a `Prop`):
- Parabolic subgroup schemes `P₂, P₁, P₆, P₁₂, P₂₆ ⊂ E₆` and `P₁^{F₄} ⊂ F₄`,
- Homogeneous quotients `X = E₆/P₂`, `E₆/P₁`, `E₆/P₆`, `E₆/P₁₂`, `E₆/P₂₆`, `F₄/P₁`,
- Correspondence morphisms `E₆/P₁ ←^{q₁} E₆/P₁₂ →^{p₁} X` and `E₆/P₆ ←^{q₆} E₆/P₂₆ →^{p₆} X`,
- Outer diagram involution `σ : X ≅ X`,
- Representations `irredP2Rep λ hλ` with the prescribed Weyl dimension `lp2Rank λ`,
- Tangent bundle `𝒯_X` and rank-22 extension candidate `T̃_X` on `X`. -/
structure E6AdjointObjects (k : Type u) [Field k] where
  P2 : AffineGroupScheme k
  P1 : AffineGroupScheme k
  P6 : AffineGroupScheme k
  P12 : AffineGroupScheme k
  P26 : AffineGroupScheme k
  P1F4 : AffineGroupScheme k
  X : HomogeneousQuotient P2 (E6GroupScheme k)
  cayleyP1 : HomogeneousQuotient P1 (E6GroupScheme k)
  cayleyP6 : HomogeneousQuotient P6 (E6GroupScheme k)
  flagP12 : HomogeneousQuotient P12 (E6GroupScheme k)
  flagP26 : HomogeneousQuotient P26 (E6GroupScheme k)
  f4Adj : HomogeneousQuotient P1F4 (F4GroupScheme k)
  q1 : flagP12.X ⟶ cayleyP1.X
  p1 : flagP12.X ⟶ X.X
  q6 : flagP26.X ⟶ cayleyP6.X
  p6 : flagP26.X ⟶ X.X
  sigmaIso : X.X ≅ X.X
  irredP2Rep : ∀ (lam : E6Weight), IsLP2Dominant lam → AlgebraicRep P2 (lp2Rank lam)
  tangentBundle : X.X.Modules
  tildeTangent : X.X.Modules

namespace E6AdjointObjects

variable {k : Type u} [Field k] (D : E6AdjointObjects k)

/-- The associated bundle for the representation supplied at weight λ,
constructed via the proved `homogeneousVectorBundle` functor! -/
def S_bundle (lam : E6Weight) (hlam : IsLP2Dominant lam) : D.X.X.Modules :=
  homogeneousVectorBundle D.X (D.irredP2Rep lam hlam)

/-- **Proved local freeness:** `𝒮^λ` is genuinely locally free of exact rank `lp2Rank λ`! -/
theorem S_bundle_locallyFree (lam : E6Weight) (hlam : IsLP2Dominant lam) :
    IsLocallyFreeOfRank (D.S_bundle lam hlam) (lp2Rank lam) :=
  homogeneousVectorBundle_locallyFree D.X (D.irredP2Rep lam hlam)

/-- Line bundle `𝒪_X(t) = 𝒮^{t·ω₂}` on `X = E₆/P₂` (`t : ℤ`). -/
lemma isLP2Dominant_twist (lam : E6Weight) (hlam : IsLP2Dominant lam) (t : ℤ) :
    IsLP2Dominant (lam + t • fundWeight 1) := by
  rcases hlam with ⟨h0, h2, h3, h4, h5⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [fundWeight, Pi.single_apply, *]

def lineBundle (t : ℤ) : D.X.X.Modules :=
  D.S_bundle (t • fundWeight 1) (by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [fundWeight, Pi.single_apply])

/-- Twisted irreducible bundle `𝒮^λ(t) = 𝒮^{λ + t·ω₂}`. -/
def S_bundleTwist (lam : E6Weight) (hlam : IsLP2Dominant lam) (t : ℤ) : D.X.X.Modules :=
  D.S_bundle (lam + t • fundWeight 1) (isLP2Dominant_twist lam hlam t)

/-- Embed any `𝒪_X`-module `M` in degree `0` of `DerivedCategory D.X.X.Modules`. -/
def inDerived (M : D.X.X.Modules) :
    letI := schemeHasDerivedCategory D.X.X
    DerivedCategory D.X.X.Modules :=
  letI := schemeHasDerivedCategory D.X.X
  (DerivedCategory.singleFunctor D.X.X.Modules 0).obj M

end E6AdjointObjects

/-- Clean, complete specification of a non-split short exact sequence
`0 → A → E → B → 0` in any abelian category (used for the contact extension
`0 → 𝒪_X → T̃_X → 𝒯_X → 0` in Sections 1.1 and 2.1 of the paper). -/
def IsNonSplitExtension {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] {A E B : 𝒜}
    (ι : A ⟶ E) (π : E ⟶ B) : Prop :=
  ∃ hzero : ι ≫ π = 0,
    (CategoryTheory.ShortComplex.mk ι π hzero).ShortExact ∧
    ¬ ∃ s : B ⟶ E, s ≫ π = 𝟙 B

/-- Specification of the scheme-theoretic zero locus `i_s : Y_s ↪ X` of a global section
`s : 𝒪_X ⟶ E` of a locally free sheaf `E` (Proposition 4.1 of the paper: `Y_s = Z(s) ≅ F₄/P₁`):
`i_s` is a closed immersion whose ideal sheaf `ker(𝒪_X → i_{s*} 𝒪_{Y_s})` coincides with
the image of the dual cosection `s^∨ : E^∨ ⟶ 𝒪_X`. -/
def IsZeroLocusOfCosection {X Y : Scheme.{u}} {Edual : X.Modules}
    (i : Y ⟶ X) (cosec : Edual ⟶ structureSheaf X) : Prop :=
  IsClosedImmersion i ∧
  ∃ (res : structureSheaf X ⟶ (Scheme.Modules.pushforward i).obj (structureSheaf Y)),
    Epi res ∧
    ∀ (W : X.Modules) (f : W ⟶ structureSheaf X),
      (f ≫ res = 0) ↔
        ∃ (e : W ⟶ CategoryTheory.Limits.image cosec),
          e ≫ CategoryTheory.Limits.image.ι cosec = f

/-- **Genuine Unmutated Cayley-Plane Derived Pullback (`q₁^*`) and Derived Pushforward (`Rp₁*`):**
the two derived functor legs of `Φ_a^{(1)}(ℱ) = Rp_{1*}(q₁^* ℱ) ⊗ 𝒪_X(a)` along
`E₆/P₁ ←^{q₁} E₆/P₁₂ →^{p₁} X` (Section 4.2 of the paper), constructed unconditionally from
Mathlib's `exactDerivedPullback` and `derivedPushforwardPlus`. -/
def cayleyPullback {Y Z : Scheme.{u}} (q : Z ⟶ Y)
    [PreservesFiniteLimits (Scheme.Modules.pullback q)] :
    letI := schemeHasDerivedCategory Y
    letI := schemeHasDerivedCategory Z
    DerivedCategory Y.Modules ⥤ DerivedCategory Z.Modules :=
  exactDerivedPullback q

def cayleyPushforwardPlus {X Z : Scheme.{u}} (p : Z ⟶ X) :
    letI := schemeHasDerivedCategory Z
    letI := schemeHasDerivedCategory X
    DerivedCategory.Plus Z.Modules ⥤ DerivedCategory.Plus X.Modules :=
  derivedPushforwardPlus p

end E6Adjoint.Geometry
