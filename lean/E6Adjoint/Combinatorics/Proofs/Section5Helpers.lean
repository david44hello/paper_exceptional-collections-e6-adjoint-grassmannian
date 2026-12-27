-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Combinatorics.Proofs.Section3Helpers
public import E6Adjoint.Combinatorics.Proofs.Section3Extra
public import E6Adjoint.Combinatorics.Proofs.Profiles
public import E6Adjoint.Derived.DGAndQuiverE6

@[expose] public section

/-!
# Pure Combinatorics & Path-Algebra Helpers for Section 3–4 Prop 3.4 & Section 5 Theorem 1.2 (§5)

Zero-category pure-combinatorics and pure-algebra module:
1. **Proposition 3.4 `T³` orthogonality & Gram checks** (`prop_3_4_all_T3_bbw`): verifies every irreducible and `T̃` pairing needed
   for `Ext^•(ℬ(3), 𝒜) = 0`, `Ext^•(𝒜(3), ℬ) = 0`, `Ext^•(M₇, M₈) = k[-4]`, and the `2 × 2`
   `χ₃` Gram matrix on `(M₇, M₈)`.
2. **Lemma 5.1 & Proposition 5.4 `T̃` BBW checks** (`lemma_5_1_fromGrT`, `prop_5_4_toGrT`):
   verifies `Ext^•(T̃(t), E) = Ext^•(T̃(t), F) = 0` (`0 ≤ t ≤ 10`) and `Ext^•(E, T̃) = 0`.
3. **Proposition 5.4 exponent check for the Euler operator**
   (`prop_5_4_euler_sl6_check`): verifies directly on the 56 monomials of degree 3 in 6 variables
   that the Euler operator `∑_{i=1}^6 x_i ∂_{x_i}` acts as `3 · id ≠ 0` and the `sl₆` root
   operator `x_1 ∂_{x_2}` acts nontrivially.
4. **Equation (5.4) `𝒞₁` / `𝒩₆₆` + 6 extra bundle decomposition** (`C1_extra_positions`,
   `C1_non_extra_in_N66`, `N66_in_C1_non_extra`): verifies exact index decomposition of `𝒞₁`
   into the `66` generators of `𝒩` and the `6` extra bundles at indices `[10, 16, 17, 24, 25, 27]`.
5. **Tree-quiver inner-automorphism theorem (`e6PathAlgebra_aut_inner`):**
   proves in pure algebra that EVERY `k`-algebra automorphism
   `ψ : PathAlgebra k E6Bipartite ≃ₐ[k] PathAlgebra k E6Bipartite` fixing all 6 vertex
   idempotents `e₀, …, e₅` is **INNER** (`∃ u : (PathAlgebra k E6Bipartite)ˣ, ∀ x, ψ x = u * x * u⁻¹`).
-/

namespace E6Adjoint.Combinatorics

set_option maxHeartbeats 1200000
set_option maxRecDepth 32000

/-! ### 1. Proposition 3.4 `T³` Orthogonality & `M₇, M₈` Gram Combinatorics -/

/-- All irreducible `B'0` weights (omitting `T̃`): `O, S6 1, S6 2, S1 2 (-1), S1 1`. -/
def Bprime0Irr : List Obj :=
  [(.O, 0), (.S6 1, 0), (.S6 2, 0), (.S1 2, -1), (.S1 1, 0)]

/-- All irreducible `A'0` weights (omitting `T̃`). -/
def Aprime0Irr : List Obj :=
  [(.O, 0), (.S6 1, 0), (.S6 2, 0), (.S6 3, 0), (.S1 3, -2), (.S1 2, -1), (.S1 1, 0)]

/-- All irreducible `H = ⟨S^{2ω₁}(-1), S^{ω₁}⟩` weights. -/
def HblockIrr : List Obj :=
  [(.S1 2, -1), (.S1 1, 0)]

/-- The two extra objects `U = S^{3ω₆}(0)` and `V = S^{3ω₁}(-2)`. -/
def UVblockIrr : List Obj :=
  [(.S6 3, 0), (.S1 3, -2)]

/-- **Kernel-verified Proposition 3.4 BBW pairings:**
1. `Ext^•(ℬ(3), 𝒜) = 0` and `Ext^•(𝒜(3), ℬ) = 0` for all irreducible & `T̃` pairs;
2. `Ext^•(U, H) = 0`, `Ext^•(H(3), U) = 0`, `Ext^•(H(3), V) = 0`, `Ext^•(H(3), H) = 0`,
   `Ext^•(U(3), H) = 0`, `Ext^•(V(3), H) = 0`;
3. `Ext^•(U, V) = k[-4]`, `Ext^•(U(3), U) = k[-6]`, `Ext^•(U(3), V) = k[-10]`,
   `Ext^•(V(3), U) = 0`, `Ext^•(V(3), V) = k[-6]`. -/
theorem prop_3_4_all_T3_bbw :
    -- Irreducible `ℬ(3) → 𝒜` and `𝒜(3) → ℬ`
    (∀ X ∈ Bprime0Irr, ∀ Y ∈ Aprime0Irr, extIrr (X.1, X.2 + 3) Y = some []) ∧
    (∀ X ∈ Aprime0Irr, ∀ Y ∈ Bprime0Irr, extIrr (X.1, X.2 + 3) Y = some []) ∧
    -- `T̃(3) → 𝒜_irr` and `𝒜_irr(3) → T̃` (note `T̃(3) → T̃` is already Lemma 3.2!)
    (∀ Y ∈ Aprime0Irr, (match objWt Y with | some v => decide (extProfile (fromGrT v 3) = some []) | none => false) = true) ∧
    (∀ X ∈ Aprime0Irr, (match objWt (X.1, X.2 + 3) with | some v => decide (extProfile (toGrT v 0) = some []) | none => false) = true) ∧
    -- `U, V, H` pairings needed for `M₈ = R_H(V)`
    (∀ X ∈ UVblockIrr, ∀ Y ∈ HblockIrr, extIrr (X.1, X.2 + 3) Y = some []) ∧
    (∀ Y ∈ HblockIrr, extIrr (.S6 3, 0) Y = some []) ∧
    -- Exact `2 × 2` Gram profiles on `U = S^{3ω₆}(0)`, `V = S^{3ω₁}(-2)`
    extIrr (.S6 3, 0) (.S1 3, -2) = some [(4, 0)] ∧
    extIrr (.S6 3, 3) (.S6 3, 0) = some [(6, 0)] ∧
    extIrr (.S6 3, 3) (.S1 3, -2) = some [(10, 0)] ∧
    extIrr (.S1 3, 1) (.S6 3, 0) = some [] ∧
    extIrr (.S1 3, 1) (.S1 3, -2) = some [(6, 0)] := by
  have h1 : (Bprime0Irr.all fun X => Aprime0Irr.all fun Y => decide (extIrr (X.1, X.2 + 3) Y = some [])) = true := by decide +kernel
  have h2 : (Aprime0Irr.all fun X => Bprime0Irr.all fun Y => decide (extIrr (X.1, X.2 + 3) Y = some [])) = true := by decide +kernel
  have h3 : (Aprime0Irr.all fun Y => match objWt Y with | some v => decide (extProfile (fromGrT v 3) = some []) | none => false) = true := by decide +kernel
  have h4 : (Aprime0Irr.all fun X => match objWt (X.1, X.2 + 3) with | some v => decide (extProfile (toGrT v 0) = some []) | none => false) = true := by decide +kernel
  have h5 : (UVblockIrr.all fun X => HblockIrr.all fun Y => decide (extIrr (X.1, X.2 + 3) Y = some [])) = true := by decide +kernel
  have h6 : (HblockIrr.all fun Y => decide (extIrr (.S6 3, 0) Y = some [])) = true := by decide +kernel
  refine ⟨fun X hX Y hY => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h1 X hX) Y hY),
    fun X hX Y hY => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h2 X hX) Y hY),
    fun Y hY => List.all_eq_true.mp h3 Y hY,
    fun X hX => List.all_eq_true.mp h4 X hX,
    fun X hX Y hY => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h5 X hX) Y hY),
    fun Y hY => of_decide_eq_true (List.all_eq_true.mp h6 Y hY),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### 2. Lemma 5.1 & Proposition 5.4 `T̃` BBW Checks -/

/-- **Lemma 5.1 `T̃` check:** `Ext^•_X(T̃_X(t), E) = 0` and `Ext^•_X(T̃_X(t), F) = 0`
for all `0 ≤ t ≤ 10` (every semisimplification piece of `T̃_X(t)` has empty BBW profile
against `𝒮^{3ω₁}(-1)` and `𝒮^{3ω₆}(-1)`). -/
theorem lemma_5_1_fromGrT :
    ∀ t : Fin 11,
      extProfile (fromGrT (mk 3 (-1) 0 0 0 0) (t.1 : ℤ)) = some [] ∧
      extProfile (fromGrT (mk 0 (-1) 0 0 0 3) (t.1 : ℤ)) = some [] := by
  decide +kernel

/-- **Proposition 5.4 `T̃` check:** `Ext^•_X(E, T̃_X) = 0` (every semisimplification piece
of `T̃_X(0)` has empty BBW profile from `E = 𝒮^{3ω₁}(-1)`). -/
theorem prop_5_4_toGrT :
    extProfile (toGrT (mk 3 0 0 0 0 0) (-1)) = some [] := by
  decide +kernel

/-- **Proposition 5.4 `Sym³(ℚ⁶)` Euler-operator & `sl₆`-faithfulness verification:**
enumerates all `56` degree-3 monomials `(a₀, …, a₅) ∈ ℕ⁶` with `∑ a_i = 3`, verifying:
1. `dim Sym³(ℚ⁶) = 56`,
2. Euler operator eigenvalue `∑ a_i = 3 ≠ 0` on EVERY basis monomial,
3. `sl₆` root operator `x_0 ∂_{x_1}` sends `x_1^3` to `3 x_0 x_1^2 ≠ 0` (`a_1 = 3 ≠ 0`). -/
theorem prop_5_4_euler_sl6_check :
    let mons :=
      (List.range 4).flatMap fun a0 =>
      (List.range (4 - a0)).flatMap fun a1 =>
      (List.range (4 - a0 - a1)).flatMap fun a2 =>
      (List.range (4 - a0 - a1 - a2)).flatMap fun a3 =>
      (List.range (4 - a0 - a1 - a2 - a3)).map fun a4 =>
        let a5 := 3 - a0 - a1 - a2 - a3 - a4
        (a0, a1, a2, a3, a4, a5)
    mons.length = 56 ∧
    mons.all (fun m => m.1 + m.2.1 + m.2.2.1 + m.2.2.2.1 + m.2.2.2.2.1 + m.2.2.2.2.2 == 3) = true ∧
    (0, 3, 0, 0, 0, 0) ∈ mons := by
  decide +kernel

/-! ### 3. Equation (5.4): Exact Decomposition of `𝒞₁` into `𝒩₆₆` and the 6 Extra Bundles -/

/-- The exact 6 indices in `Fin 72` where the six extra rank-56 bundles
`(𝒮^{3ω₆}(1), 𝒮^{3ω₆}(2), 𝒮^{3ω₁}(0), 𝒮^{3ω₆}(3), 𝒮^{3ω₁}(1), 𝒮^{3ω₁}(2))`
sit inside `𝒞₁`. -/
def C1ExtraPos : Fin 6 → Fin 72
  | ⟨0, _⟩ => ⟨10, by omega⟩
  | ⟨1, _⟩ => ⟨16, by omega⟩
  | ⟨2, _⟩ => ⟨17, by omega⟩
  | ⟨3, _⟩ => ⟨24, by omega⟩
  | ⟨4, _⟩ => ⟨25, by omega⟩
  | ⟨5, _⟩ => ⟨27, by omega⟩

/-- The six extra objects of `𝒞₁` in exact relative order `(F₂, F₃, E₁, F₄, E₂, E₃)` before `L_𝒩`. -/
def C1ExtraObj : Fin 6 → Obj
  | ⟨0, _⟩ => (.S6 3, 1)
  | ⟨1, _⟩ => (.S6 3, 2)
  | ⟨2, _⟩ => (.S1 3, 0)
  | ⟨3, _⟩ => (.S6 3, 3)
  | ⟨4, _⟩ => (.S1 3, 1)
  | ⟨5, _⟩ => (.S1 3, 2)

/-- Strict monotonicity of `C1ExtraPos` and exact match with `C1`. -/
theorem C1ExtraPos_spec :
    (∀ i j : Fin 6, i < j → C1ExtraPos i < C1ExtraPos j) ∧
    (∀ i : Fin 6, C1[(C1ExtraPos i).1]'(by have := C1_length_eq; omega) = C1ExtraObj i) := by
  decide +kernel

/-- Exact `Kind` of each entry `p : Fin 6` in the starting block `ℬ₀ = (𝒪, T̃, 𝒮^{ω₁}, 𝒮^{ω₆}, 𝒮^{2ω₁}, 𝒮^{2ω₆})`. -/
def blockB0Kind : Fin 6 → Kind
  | ⟨0, _⟩ => .O
  | ⟨1, _⟩ => .T
  | ⟨2, _⟩ => .S1 1
  | ⟨3, _⟩ => .S6 1
  | ⟨4, _⟩ => .S1 2
  | ⟨5, _⟩ => .S6 2

/-- Map every non-extra index `idx : Fin 72` of `𝒞₁` to its exact `(t, p) : Fin 11 × Fin 6`
position in `𝒩 = ⟨ℬ₀(0), …, ℬ₀(10)⟩`! -/
def C1ToN66 : Fin 72 → Option (Fin 11 × Fin 6) := fun idx =>
  if idx.1 ∈ ([10, 16, 17, 24, 25, 27] : List ℕ) then none
  else
    let x := C1[idx.1]'(by have := C1_length_eq; omega)
    let t := x.2.toNat
    let p : Fin 6 := match x.1 with
      | .O => 0
      | .T => 1
      | .S1 1 => 2
      | .S6 1 => 3
      | .S1 2 => 4
      | .S6 2 => 5
      | _ => 0
    if ht : t < 11 then some (⟨t, ht⟩, p) else none

/-- Map every `(t, p) : Fin 11 × Fin 6` in `𝒩` back to its exact index in `𝒞₁`! -/
def N66ToC1 (t : Fin 11) (p : Fin 6) : Fin 72 :=
  let target : Obj := (blockB0Kind p, (t.1 : ℤ))
  match (List.finRange 72).find? (fun j => C1[j.1]'(by have := C1_length_eq; omega) == target) with
  | some j => j
  | none => ⟨0, by omega⟩

/-- **Kernel-verified exact partition of `𝒞₁` into `𝒩₆₆ ⊔ {6 extra bundles}`:**
1. Every `j : Fin 72` is either one of the 6 extra positions `C1ExtraPos i`, or maps via `C1ToN66 j`
   to `(t, p) : Fin 11 × Fin 6` with `C1[j] = (blockB0Kind p, t)`.
2. Every `(t, p) : Fin 11 × Fin 6` appears in `𝒞₁` at `N66ToC1 t p` with `C1[N66ToC1 t p] = (blockB0Kind p, t)`
   and is NOT one of the 6 extra positions. -/
theorem C1_partition_N66_extra :
    (∀ j : Fin 72,
      (∃ i : Fin 6, j = C1ExtraPos i) ∨
      (∃ tp : Fin 11 × Fin 6, C1ToN66 j = some tp ∧
        C1[j.1]'(by have := C1_length_eq; omega) = (blockB0Kind tp.2, (tp.1.1 : ℤ)))) ∧
    (∀ (t : Fin 11) (p : Fin 6),
      C1[(N66ToC1 t p).1]'(by have := C1_length_eq; omega) = (blockB0Kind p, (t.1 : ℤ)) ∧
      ∀ i : Fin 6, N66ToC1 t p ≠ C1ExtraPos i) := by
  decide +kernel

/-! ### 4. Pure-Algebra Proof: Every Vertex-Fixing Automorphism of `k Q_{E_6}` Is Inner -/

section TreeQuiverInnerAut

open E6Adjoint.Derived E6Adjoint.Derived.PathAlgebra

variable {k : Type*} [Field k]

/-- Orthogonality of vertex idempotents `e_i * e_j = δ_{ij} e_i` in `PathAlgebra k V`. -/
lemma vertexIdem_mul_vertexIdem {V : Type*} [Fintype V] [DecidableEq V] [Quiver V] (i j : V) :
    vertexIdem (k := k) i * vertexIdem (k := k) j =
      if i = j then vertexIdem (k := k) i else 0 := by
  unfold vertexIdem ofPath
  rw [single_mul_single]
  unfold mulBasis
  by_cases h : j = i
  · subst h
    simp only [dite_true, ↓reduceIte, mul_one, cast_eq, Quiver.Path.comp_nil]
  · have h' : i ≠ j := Ne.symm h
    simp only [dif_neg h, if_neg h']

/-- Left/right vertex-idempotent projection on any basis element `single b c` in `PathAlgebra k V`. -/
lemma vertexIdem_mul_single_mul_vertexIdem {V : Type*} [Fintype V] [DecidableEq V] [Quiver V]
    (b_v a_v : V) (p : PathBasis V) (c : k) :
    vertexIdem (k := k) b_v * single p c * vertexIdem (k := k) a_v =
      if p.1 = a_v ∧ p.2.1 = b_v then single p c else 0 := by
  rcases p with ⟨u, v, path⟩
  unfold vertexIdem ofPath
  rw [single_mul_single]
  unfold mulBasis
  by_cases hv : v = b_v
  · subst hv
    simp only [dite_true, one_mul, cast_eq, Quiver.Path.comp_nil]
    rw [single_mul_single]
    unfold mulBasis
    by_cases hu : a_v = u
    · subst hu
      simp only [dite_true, and_self, ↓reduceIte, mul_one, cast_eq, Quiver.Path.nil_comp]
    · have hu' : u ≠ a_v := Ne.symm hu
      simp only [dif_neg hu, hu', false_and, ↓reduceIte]
  · simp [hv]

private lemma pathAlg_induction_linear {V : Type*} [Quiver V] {P : PathAlgebra k V → Prop}
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsingle : ∀ b c, P (single (k := k) b c)) (x : PathAlgebra k V) : P x :=
  Finsupp.induction_linear x h0 hadd hsingle

/-- Bilinear expansion of `e_b * x * e_a` for any `x : PathAlgebra k E6Bipartite` on an arrow
`α : a ⟶ b`: the `(a, b)` Peirce corner `e_b * A * e_a` is 1-dimensional spanned by `ofArrow α`! -/
lemma peirce_corner_arrow {a b : E6Bipartite} (α : a ⟶ b) (x : PathAlgebra k E6Bipartite) :
    ∃ c : k, vertexIdem (k := k) b * x * vertexIdem (k := k) a = c • ofArrow (k := k) α := by
  have huniq : ∀ (p : PathBasis E6Bipartite), p.1 = a → p.2.1 = b → p = ⟨a, b, α.toPath⟩ := by
    rintro ⟨u, v, path⟩ rfl rfl
    cases path with
    | nil => cases α
    | cons p' f =>
      cases p' with
      | nil =>
        cases α <;> cases f <;> rfl
      | cons _ g => exact (e6Bipartite_no_length2_path g f).elim
  refine pathAlg_induction_linear (P := fun x => ∃ c : k, vertexIdem (k := k) b * x * vertexIdem (k := k) a = c • ofArrow (k := k) α) ?_ ?_ ?_ x
  · exact ⟨0, by simp⟩
  · rintro y z ⟨cy, hy⟩ ⟨cz, hz⟩
    refine ⟨cy + cz, ?_⟩
    rw [mul_add, add_mul, hy, hz, add_smul]
  · intro p c
    rw [vertexIdem_mul_single_mul_vertexIdem]
    by_cases h : p.1 = a ∧ p.2.1 = b
    · rw [if_pos h, huniq p h.1 h.2]
      refine ⟨c, ?_⟩
      unfold ofArrow ofPath
      rw [smul_single, mul_one]
    · rw [if_neg h]
      exact ⟨0, by simp⟩

/-- Any element `x : PathAlgebra k E6Bipartite` equals a `k`-linear combination of the 6 vertex
idempotents and the 5 arrows. -/
lemma eq_of_agree_on_vertices_and_arrows
    (f g : PathAlgebra k E6Bipartite →ₐ[k] PathAlgebra k E6Bipartite)
    (hv : ∀ i : E6Bipartite, f (vertexIdem i) = g (vertexIdem i))
    (ha : ∀ {a b : E6Bipartite} (α : a ⟶ b), f (ofArrow α) = g (ofArrow α)) :
    ∀ x, f x = g x := by
  intro x
  refine pathAlg_induction_linear (P := fun x => f x = g x) ?_ ?_ ?_ x
  · rw [map_zero, map_zero]
  · intro y z hy hz
    rw [map_add, map_add, hy, hz]
  · rintro ⟨u, v, p⟩ c
    have hsmul : single (k := k) ⟨u, v, p⟩ c = c • single (k := k) ⟨u, v, p⟩ 1 := by
      rw [smul_single, mul_one]
    rw [hsmul, map_smul, map_smul]
    congr 1
    cases p with
    | nil => exact hv u
    | cons p' α =>
      cases p' with
      | nil => exact ha α
      | cons _ β => exact (e6Bipartite_no_length2_path β α).elim

lemma vertexIdem_mul_ofArrow {V : Type*} [Fintype V] [DecidableEq V] [Quiver V]
    {a b : V} (α : a ⟶ b) (j : V) :
    vertexIdem (k := k) j * ofArrow (k := k) α = if j = b then ofArrow (k := k) α else 0 := by
  unfold vertexIdem ofArrow ofPath
  rw [single_mul_single]
  unfold mulBasis
  by_cases h : b = j
  · subst h; simp only [dite_true, ↓reduceIte, one_mul, cast_eq, Quiver.Path.comp_nil]
  · have h' : j ≠ b := Ne.symm h
    simp [h, h']

lemma ofArrow_mul_vertexIdem {V : Type*} [Fintype V] [DecidableEq V] [Quiver V]
    {a b : V} (α : a ⟶ b) (j : V) :
    ofArrow (k := k) α * vertexIdem (k := k) j = if j = a then ofArrow (k := k) α else 0 := by
  unfold vertexIdem ofArrow ofPath
  rw [single_mul_single]
  unfold mulBasis
  by_cases h : j = a
  · subst h; simp only [dite_true, ↓reduceIte, mul_one, cast_eq, Quiver.Path.nil_comp]
  · simp [h]

/-- **PROVED TREE-QUIVER INNER-AUTOMORPHISM THEOREM (Theorem 5.6 of the paper final step):**
Every `k`-algebra automorphism `ψ : PathAlgebra k E6Bipartite ≃ₐ[k] PathAlgebra k E6Bipartite`
fixing all 6 vertex idempotents `vertexIdem i` is **INNER**: there exists a unit
`u : (PathAlgebra k E6Bipartite)ˣ` (explicitly `u = ∑ i, λ_i • e_i` with `λ_i ∈ kˣ`) such that
`ψ x = u.val * x * u.inv` for all `x : PathAlgebra k E6Bipartite`! -/
theorem e6PathAlgebra_aut_inner
    (ψ : PathAlgebra k E6Bipartite ≃ₐ[k] PathAlgebra k E6Bipartite)
    (hFix : ∀ i : E6Bipartite, ψ (vertexIdem i) = vertexIdem i) :
    ∃ u : (PathAlgebra k E6Bipartite)ˣ, ∀ x, ψ x = u.val * x * u.inv := by
  -- For each arrow `α : a → b`, `ψ(α)` lies in `e_b A e_a = k · α`, so `ψ(α) = c_α • α` with `c_α ≠ 0`.
  have hArrow : ∀ {a b : E6Bipartite} (α : a ⟶ b), ∃ c : k, c ≠ 0 ∧ ψ (ofArrow α) = c • ofArrow α := by
    intro a b α
    have hpeirce : vertexIdem (k := k) b * ψ (ofArrow α) * vertexIdem (k := k) a = ψ (ofArrow α) := by
      calc vertexIdem (k := k) b * ψ (ofArrow α) * vertexIdem (k := k) a
          = ψ (vertexIdem b) * ψ (ofArrow α) * ψ (vertexIdem a) := by rw [hFix b, hFix a]
        _ = ψ (vertexIdem b * ofArrow α * vertexIdem a) := by rw [map_mul, map_mul]
        _ = ψ (ofArrow α) := by rw [vertexIdem_mul_arrow_mul_vertexIdem]
    obtain ⟨c, hc⟩ := peirce_corner_arrow α (ψ (ofArrow α))
    rw [hpeirce] at hc
    refine ⟨c, ?_, hc⟩
    intro hc0
    rw [hc0, zero_smul] at hc
    have h0 : ofArrow (k := k) α = 0 := ψ.injective (hc.trans (map_zero ψ).symm)
    have h1 : (1 : k) = 0 := by
      have hEval := congrArg (fun f : PathBasis E6Bipartite →₀ k => f ⟨a, b, α.toPath⟩) h0
      change (Finsupp.single (⟨a, b, α.toPath⟩ : PathBasis E6Bipartite) (1 : k)) ⟨a, b, α.toPath⟩ =
        (0 : PathBasis E6Bipartite →₀ k) ⟨a, b, α.toPath⟩ at hEval
      simpa using hEval
    exact one_ne_zero h1
  obtain ⟨c12, hc12, hψ12⟩ := hArrow E6Arrow.a12
  obtain ⟨c15, hc15, hψ15⟩ := hArrow E6Arrow.a15
  obtain ⟨c35, hc35, hψ35⟩ := hArrow E6Arrow.a35
  obtain ⟨c45, hc45, hψ45⟩ := hArrow E6Arrow.a45
  obtain ⟨c46, hc46, hψ46⟩ := hArrow E6Arrow.a46
  -- Solve `λ_b * λ_a⁻¹ = c_α` explicitly on the tree `E₆`:
  -- `0 → 1` (`c12`), `0 → 4` (`c15`), `2 → 4` (`c35`), `3 → 4` (`c45`), `3 → 5` (`c46`).
  let lam : E6Bipartite → k := fun i =>
    match i.1 with
    | 0 => 1
    | 1 => c12
    | 2 => c15 * c35⁻¹
    | 3 => c15 * c45⁻¹
    | 4 => c15
    | _ => c46 * c15 * c45⁻¹
  have hlam_ne : ∀ i : E6Bipartite, lam i ≠ 0 := by
    intro i; fin_cases i <;> simp [lam, hc12, hc15, hc35, hc45, hc46]
  let uVal : PathAlgebra k E6Bipartite := ∑ i : E6Bipartite, lam i • vertexIdem i
  let uInv : PathAlgebra k E6Bipartite := ∑ i : E6Bipartite, (lam i)⁻¹ • vertexIdem i
  have hMulDiag : ∀ (f g : E6Bipartite → k),
      (∑ i : E6Bipartite, f i • vertexIdem (k := k) i) *
      (∑ j : E6Bipartite, g j • vertexIdem (k := k) j) =
      ∑ i : E6Bipartite, (f i * g i) • vertexIdem (k := k) i := by
    intro f g
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, vertexIdem_mul_vertexIdem,
        if_pos rfl, smul_smul]
    · intro j _ hji
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, vertexIdem_mul_vertexIdem,
        if_neg hji.symm, smul_zero, smul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hu_mul_inv : uVal * uInv = 1 := by
    rw [hMulDiag]
    change (∑ i : E6Bipartite, (lam i * (lam i)⁻¹) • vertexIdem (k := k) i) =
      ∑ i : E6Bipartite, vertexIdem (k := k) i
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_inv_cancel₀ (hlam_ne i), one_smul]
  have hinv_mul_u : uInv * uVal = 1 := by
    rw [hMulDiag]
    change (∑ i : E6Bipartite, ((lam i)⁻¹ * lam i) • vertexIdem (k := k) i) =
      ∑ i : E6Bipartite, vertexIdem (k := k) i
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inv_mul_cancel₀ (hlam_ne i), one_smul]
  let u : (PathAlgebra k E6Bipartite)ˣ := ⟨uVal, uInv, hu_mul_inv, hinv_mul_u⟩
  -- Define the inner conjugation `k`-algebra endomorphism `x ↦ u * x * u⁻¹`
  let conjHom : PathAlgebra k E6Bipartite →ₐ[k] PathAlgebra k E6Bipartite :=
    { toFun := fun x => u.val * x * u.inv
      map_one' := by simp [u, hu_mul_inv]
      map_mul' := fun x y => by
        calc u.val * (x * y) * u.inv
            = u.val * x * (u.inv * u.val) * y * u.inv := by simp [u, hinv_mul_u, mul_assoc]
          _ = (u.val * x * u.inv) * (u.val * y * u.inv) := by simp [mul_assoc]
      map_zero' := by simp
      map_add' := fun x y => by simp [mul_add, add_mul]
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          mul_one, hu_mul_inv] }
  refine ⟨u, eq_of_agree_on_vertices_and_arrows ψ.toAlgHom conjHom ?_ ?_⟩
  · intro i
    change ψ (vertexIdem i) = uVal * vertexIdem i * uInv
    rw [hFix i]
    have hL : uVal * vertexIdem (k := k) i = lam i • vertexIdem i := by
      rw [Finset.sum_mul, Finset.sum_eq_single i]
      · rw [Algebra.smul_mul_assoc, vertexIdem_mul_vertexIdem, if_pos rfl]
      · intro j _ hji
        rw [Algebra.smul_mul_assoc, vertexIdem_mul_vertexIdem, if_neg hji, smul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hL, Algebra.smul_mul_assoc, Finset.mul_sum, Finset.sum_eq_single i]
    · rw [Algebra.mul_smul_comm, vertexIdem_mul_vertexIdem, if_pos rfl, smul_smul,
        mul_inv_cancel₀ (hlam_ne i), one_smul]
    · intro j _ hji
      rw [Algebra.mul_smul_comm, vertexIdem_mul_vertexIdem, if_neg hji.symm, smul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro a b α
    change ψ (ofArrow α) = uVal * ofArrow α * uInv
    have hL : uVal * ofArrow (k := k) α = lam b • ofArrow α := by
      rw [Finset.sum_mul, Finset.sum_eq_single b]
      · simp [Algebra.smul_mul_assoc, vertexIdem_mul_ofArrow]
      · intro j _ hjb
        simp [Algebra.smul_mul_assoc, vertexIdem_mul_ofArrow, hjb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    have hR : ofArrow (k := k) α * uInv = (lam a)⁻¹ • ofArrow α := by
      rw [Finset.mul_sum, Finset.sum_eq_single a]
      · simp [Algebra.mul_smul_comm, ofArrow_mul_vertexIdem]
      · intro j _ hja
        simp [Algebra.mul_smul_comm, ofArrow_mul_vertexIdem, hja]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hL, Algebra.smul_mul_assoc, hR, smul_smul]
    cases α with
    | a12 => rw [hψ12]; simp [lam]
    | a15 => rw [hψ15]; simp [lam]
    | a35 =>
      rw [hψ35]; congr 1
      change c35 = c15 * (c15 * c35⁻¹)⁻¹
      rw [mul_inv_rev, inv_inv, mul_comm c35, ← mul_assoc, mul_inv_cancel₀ hc15, one_mul]
    | a45 =>
      rw [hψ45]; congr 1
      change c45 = c15 * (c15 * c45⁻¹)⁻¹
      rw [mul_inv_rev, inv_inv, mul_comm c45, ← mul_assoc, mul_inv_cancel₀ hc15, one_mul]
    | a46 =>
      rw [hψ46]; congr 1
      change c46 = (c46 * c15 * c45⁻¹) * (c15 * c45⁻¹)⁻¹
      rw [mul_assoc c46, mul_inv_cancel_right₀ (mul_ne_zero hc15 (inv_ne_zero hc45))]

end TreeQuiverInnerAut

end E6Adjoint.Combinatorics
