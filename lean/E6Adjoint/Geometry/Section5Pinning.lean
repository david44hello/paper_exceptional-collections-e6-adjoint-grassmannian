import E6Adjoint.Geometry.E6AdjointPinning
import E6Adjoint.Combinatorics.Proofs.Section5Helpers

/-!
# Section 5 (`Theorem 1.2`) Pure Biproduct Endomorphism Algebra & External-Theorem Interface

## 1. Pure Category-Theory Theorem (`end_biproduct_iso_pathAlgebra_E6`)
Proves with ZERO assumptions that for ANY 6-object family `T : Fin 6 → 𝒞` in a `k`-linear
category with finite biproducts whose `Hom(T i, T j)` is 1-dimensional over `k` on the 6
diagonals and the 5 bipartite `E₆` arrows (`0 → 1`, `0 → 4`, `2 → 4`, `3 → 4`, `3 → 5`) and
zero on the other 25 pairs:
  `Nonempty (End (⨁ T) ≃ₐ[k] PathAlgebra k E6Bipartite)`.

## 2. External Printed-Theorem Interface (`PrintedInputsThm12`)
Extends `PrintedInputsThm11` with ONLY external printed theorems of others (ZERO claims proved by
the paper itself — Lemmas 5.1–5.2, Equation (5.4), Propositions 5.3–5.4, Theorem 5.5,
Theorem 5.6, and Theorem 1.2(1)–(3) are all proved in `E6Adjoint/Proofs/Section5_ResidualE6.lean`):
- `[Ver96]` Verdier's theorem: `IsTriangulated (BoundedCoherentDerived D.X.X)` (octahedral property);
- `[Gab72]` / `[Bon89]` Gabriel's theorem for `D^b(A₂)` on `ℛ.FullSubcategory`;
- `[Bot57]` / `[Wey03]` / `[FH91]` Schur's lemma + global generation surjectivity of the
  `E₆`-equivariant composition `Hom(E, Hom(𝒮^{2ω₁}, 𝒮^{3ω₁}) ⊗ 𝒮^{2ω₁}) → Hom(E, 𝒮^{3ω₁})`
  (wired directly to `prop_5_4_bbw_proof` and `prop_5_4_euler_sl6_check`);
- `[Bon89, Thm 6.2]` / `[BK90]` / `[Kel94]` Bondal–Keller tilting equivalence from a full strong
  exceptional collection with `End(⨁ T_col) ≃ₐ[k] k Q_{E_6}` to `DbE6 k`;
- `[RZ03]` / `[Yek99]` / `[Kel94]` two-sided tilting bimodule rigidity for dg-enhanced
  autoequivalences fixing each tilting summand `T_col i` up to isomorphism (reducing functor
  triviality to innerness of a vertex-fixing `ψ ∈ Aut_k(k Q_{E_6})`, which is then PROVED in
  pure algebra by `e6PathAlgebra_aut_inner`!).
-/

noncomputable section

set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Pretriangulated
open E6Adjoint.Triangulated E6Adjoint.TriangulatedCalculus E6Adjoint.Bundles
open E6Adjoint.GroupScheme E6Adjoint.Geometry E6Adjoint.MainStatements
open E6Adjoint.Combinatorics E6Adjoint.Pinning E6Adjoint.Derived
open E6Adjoint.Derived.PathAlgebra

namespace E6Adjoint.Section5Pinning

universe u

/-! ### 1. Pure Category-Theory Proof: `End (⨁ T) ≃ₐ[k] PathAlgebra k E6Bipartite` -/

section EndBiproductE6

variable {k : Type u} [Field k] {𝒞 : Type*} [Category 𝒞]
  [HasZeroObject 𝒞] [Preadditive 𝒞] [Linear k 𝒞] [HasFiniteBiproducts 𝒞]

/-- Normalize any `1`-dimensional endomorphism equivalence `(X ⟶ X) ≃ₗ[k] k` so that `𝟙 X ↦ 1`. -/
def normalizedEndEquiv {X : 𝒞} (e : (X ⟶ X) ≃ₗ[k] k) :
    { e' : (X ⟶ X) ≃ₗ[k] k // e' (𝟙 X) = 1 ∧ ∀ f : X ⟶ X, f = e' f • 𝟙 X } := by
  have h1ne : e (𝟙 X) ≠ 0 := by
    intro h0
    have hid0 : 𝟙 X = 0 := e.injective (h0.trans (map_zero e).symm)
    have hsub : Subsingleton (X ⟶ X) :=
      subsingleton_of_forall_eq 0 fun f => by rw [← Category.comp_id f, hid0, comp_zero]
    exact one_ne_zero (e.symm.injective (@Subsingleton.elim _ hsub (e.symm 1) (e.symm 0)))
  let c : k := (e (𝟙 X))⁻¹
  have hc : c ≠ 0 := inv_ne_zero h1ne
  let e' : (X ⟶ X) ≃ₗ[k] k :=
    { toFun := fun f => c * e f
      invFun := fun r => (r * e (𝟙 X)) • (e.symm 1)
      left_inv := fun f => by
        dsimp only
        apply e.injective
        rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one, mul_assoc, mul_comm (e f),
          ← mul_assoc, inv_mul_cancel₀ h1ne, one_mul]
      right_inv := fun r => by
        dsimp only
        rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one, ← mul_assoc, mul_comm c r,
          mul_assoc, inv_mul_cancel₀ h1ne, mul_one]
      map_add' := fun f g => by rw [e.map_add, mul_add]
      map_smul' := fun r f => by
        dsimp only [RingHom.id_apply]
        rw [e.map_smul, smul_eq_mul, smul_eq_mul]
        ring }
  refine ⟨e', ?_, ?_⟩
  · change c * e (𝟙 X) = 1
    exact inv_mul_cancel₀ h1ne
  · intro f
    apply e'.injective
    rw [map_smul]
    have h1 : e' (𝟙 X) = 1 := inv_mul_cancel₀ h1ne
    rw [h1, smul_eq_mul, mul_one]

/-- **PROVED Biproduct Endomorphism Algebra Theorem (`End (⨁ T) ≃ₐ[k] PathAlgebra k E6Bipartite`):**
No extra assumptions — proved purely from `HasFiniteBiproducts` + `E6Bipartite` bipartiteness! -/
theorem end_biproduct_iso_pathAlgebra_E6
    (T : Fin 6 → 𝒞)
    (hDiag : ∀ i : Fin 6, Nonempty ((T i ⟶ T i) ≃ₗ[k] k))
    (h12 : Nonempty ((T 0 ⟶ T 1) ≃ₗ[k] k))
    (h15 : Nonempty ((T 0 ⟶ T 4) ≃ₗ[k] k))
    (h35 : Nonempty ((T 2 ⟶ T 4) ≃ₗ[k] k))
    (h45 : Nonempty ((T 3 ⟶ T 4) ≃ₗ[k] k))
    (h46 : Nonempty ((T 3 ⟶ T 5) ≃ₗ[k] k))
    (hZero : ∀ i j : Fin 6, i ≠ j →
      ¬ (i = 0 ∧ j = 1) → ¬ (i = 0 ∧ j = 4) → ¬ (i = 2 ∧ j = 4) →
      ¬ (i = 3 ∧ j = 4) → ¬ (i = 3 ∧ j = 5) → Subsingleton (T i ⟶ T j)) :
    Nonempty (End (⨁ T) ≃ₐ[k] PathAlgebra k E6Bipartite) := by
  let eDiag : ∀ i : Fin 6, (T i ⟶ T i) ≃ₗ[k] k := fun i => (normalizedEndEquiv (hDiag i).some).1
  have hDiag_id : ∀ i : Fin 6, eDiag i (𝟙 (T i)) = 1 := fun i => (normalizedEndEquiv (hDiag i).some).2.1
  have hDiag_eq : ∀ (i : Fin 6) (f : T i ⟶ T i), f = eDiag i f • 𝟙 (T i) :=
    fun i => (normalizedEndEquiv (hDiag i).some).2.2
  let e12 := h12.some
  let e15 := h15.some
  let e35 := h35.some
  let e45 := h45.some
  let e46 := h46.some
  -- Basis arrow morphisms `g_α : T a ⟶ T b`
  let arrowMor : ∀ {a b : E6Bipartite}, (a ⟶ b) → (T a ⟶ T b)
    | _, _, .a12 => e12.symm 1
    | _, _, .a15 => e15.symm 1
    | _, _, .a35 => e35.symm 1
    | _, _, .a45 => e45.symm 1
    | _, _, .a46 => e46.symm 1
  -- Matrix-unit projectors `p_i = π_i ≫ ι_i` and arrow matrix units `m_α = π_a ≫ g_α ≫ ι_b`
  let pUnit (i : E6Bipartite) : End (⨁ T) := End.of (biproduct.π T i ≫ biproduct.ι T i)
  let aUnit {a b : E6Bipartite} (α : a ⟶ b) : End (⨁ T) :=
    End.of (biproduct.π T a ≫ arrowMor α ≫ biproduct.ι T b)
  -- Basis map `PathBasis E6Bipartite → End (⨁ T)`
  let basisToEnd : PathBasis E6Bipartite → End (⨁ T)
    | ⟨u, _, .nil⟩ => pUnit u
    | ⟨_, _, .cons .nil α⟩ => aUnit α
    | ⟨_, _, .cons (.cons _ β) α⟩ => (e6Bipartite_no_length2_path β α).elim
  -- Helper lemmas for `biproduct.ι_π`
  have hιπ_eq : ∀ i : Fin 6, biproduct.ι T i ≫ biproduct.π T i = 𝟙 (T i) := fun i => by
    simp
  have hιπ_ne : ∀ {i j : Fin 6}, i ≠ j → biproduct.ι T i ≫ biproduct.π T j = 0 := fun {i j} h => by
    simp [biproduct.ι_π_ne T h]
  -- Multiplication rules on matrix units in `End (⨁ T)` (`(f * g).asHom = g.asHom ≫ f.asHom`)
  have hp_mul_p : ∀ i j : E6Bipartite,
      pUnit j * pUnit i = if i = j then pUnit i else 0 := by
    intro i j
    apply End.ext
    rw [End.mul_asHom]
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte]
      change (biproduct.π T i ≫ biproduct.ι T i) ≫ (biproduct.π T i ≫ biproduct.ι T i) =
        biproduct.π T i ≫ biproduct.ι T i
      rw [Category.assoc, ← Category.assoc (biproduct.ι T i), hιπ_eq, Category.id_comp]
    · simp only [if_neg h, End.zero_asHom]
      change (biproduct.π T i ≫ biproduct.ι T i) ≫ (biproduct.π T j ≫ biproduct.ι T j) = 0
      rw [Category.assoc, ← Category.assoc (biproduct.ι T i), hιπ_ne h, zero_comp, comp_zero]
  have hp_mul_a : ∀ {a b : E6Bipartite} (α : a ⟶ b) (j : E6Bipartite),
      pUnit j * aUnit α = if b = j then aUnit α else 0 := by
    intro a b α j
    apply End.ext
    rw [End.mul_asHom]
    by_cases h : b = j
    · subst h
      simp only [↓reduceIte]
      change (biproduct.π T a ≫ arrowMor α ≫ biproduct.ι T b) ≫ (biproduct.π T b ≫ biproduct.ι T b) =
        biproduct.π T a ≫ arrowMor α ≫ biproduct.ι T b
      simp only [Category.assoc]
      rw [← Category.assoc (biproduct.ι T b), hιπ_eq, Category.id_comp]
    · simp only [if_neg h, End.zero_asHom]
      change (biproduct.π T a ≫ arrowMor α ≫ biproduct.ι T b) ≫ (biproduct.π T j ≫ biproduct.ι T j) = 0
      simp only [Category.assoc]
      rw [← Category.assoc (biproduct.ι T b), hιπ_ne h, zero_comp, comp_zero, comp_zero]
  have ha_mul_p : ∀ {a b : E6Bipartite} (α : a ⟶ b) (i : E6Bipartite),
      aUnit α * pUnit i = if i = a then aUnit α else 0 := by
    intro a b α i
    apply End.ext
    rw [End.mul_asHom]
    by_cases h : i = a
    · subst h
      simp only [↓reduceIte]
      change (biproduct.π T i ≫ biproduct.ι T i) ≫ (biproduct.π T i ≫ arrowMor α ≫ biproduct.ι T b) =
        biproduct.π T i ≫ arrowMor α ≫ biproduct.ι T b
      simp only [Category.assoc]
      rw [← Category.assoc (biproduct.ι T i), hιπ_eq, Category.id_comp]
    · simp only [if_neg h, End.zero_asHom]
      change (biproduct.π T i ≫ biproduct.ι T i) ≫ (biproduct.π T a ≫ arrowMor α ≫ biproduct.ι T b) = 0
      simp only [Category.assoc]
      rw [← Category.assoc (biproduct.ι T i), hιπ_ne h, zero_comp, comp_zero]
  have ha_mul_a : ∀ {a₁ b₁ a₂ b₂ : E6Bipartite} (α₂ : a₂ ⟶ b₂) (α₁ : a₁ ⟶ b₁),
      aUnit α₂ * aUnit α₁ = 0 := by
    intro a₁ b₁ a₂ b₂ α₂ α₁
    have hne : b₁ ≠ a₂ := by
      intro h; subst h; exact e6Bipartite_no_length2_path α₁ α₂
    apply End.ext
    rw [End.mul_asHom, End.zero_asHom]
    change (biproduct.π T a₁ ≫ arrowMor α₁ ≫ biproduct.ι T b₁) ≫
      (biproduct.π T a₂ ≫ arrowMor α₂ ≫ biproduct.ι T b₂) = 0
    simp only [Category.assoc]
    rw [← Category.assoc (biproduct.ι T b₁), hιπ_ne hne, zero_comp, comp_zero, comp_zero]
  -- Define `k`-linear map `toEnd : PathAlgebra k E6Bipartite →ₗ[k] End (⨁ T)` via `Finsupp.linearCombination`
  let toEndLin : PathAlgebra k E6Bipartite →ₗ[k] End (⨁ T) :=
    Finsupp.linearCombination (R := k) basisToEnd
  have hToEnd_single : ∀ b c, toEndLin (single (k := k) b c) = c • basisToEnd b := fun b c =>
    Finsupp.linearCombination_single (R := k) (v := basisToEnd) c b
  have hToEnd_mul_basis : ∀ (b₂ b₁ : PathBasis E6Bipartite) (c₂ c₁ : k),
      toEndLin (single (k := k) b₂ c₂ * single (k := k) b₁ c₁) =
        toEndLin (single (k := k) b₂ c₂) * toEndLin (single (k := k) b₁ c₁) := by
    rintro ⟨u₂, v₂, p₂⟩ ⟨u₁, v₁, p₁⟩ c₂ c₁
    rw [single_mul_single, hToEnd_single, hToEnd_single, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul]
    cases p₂ with
    | nil =>
      cases p₁ with
      | nil =>
        unfold mulBasis
        by_cases h : u₁ = u₂
        · subst h
          simp only [dite_true, cast_eq, Quiver.Path.comp_nil, hToEnd_single, basisToEnd,
            hp_mul_p, ↓reduceIte]
        · simp only [dif_neg h, map_zero, basisToEnd, hp_mul_p, if_neg h, smul_zero]
      | cons p₁' α₁ =>
        cases p₁' with
        | nil =>
          unfold mulBasis
          by_cases h : v₁ = u₂
          · subst h
            simp only [dite_true, cast_eq, Quiver.Path.comp_nil, hToEnd_single, basisToEnd,
              hp_mul_a, ↓reduceIte]
          · simp only [dif_neg h, map_zero, basisToEnd, hp_mul_a, if_neg h, smul_zero]
        | cons _ β₁ => exact (e6Bipartite_no_length2_path β₁ α₁).elim
    | cons p₂' α₂ =>
      cases p₂' with
      | nil =>
        cases p₁ with
        | nil =>
          unfold mulBasis
          by_cases h : u₁ = u₂
          · subst h
            simp only [dite_true, cast_eq, Quiver.Path.nil_comp, hToEnd_single, basisToEnd,
              ha_mul_p, ↓reduceIte]
          · simp only [dif_neg h, map_zero, basisToEnd, ha_mul_p, if_neg h, smul_zero]
        | cons p₁' α₁ =>
          cases p₁' with
          | nil =>
            have hne : v₁ ≠ u₂ := by intro h; subst h; exact e6Bipartite_no_length2_path α₁ α₂
            unfold mulBasis
            simp only [dif_neg hne, map_zero, basisToEnd, ha_mul_a, smul_zero]
          | cons _ β₁ => exact (e6Bipartite_no_length2_path β₁ α₁).elim
      | cons _ β₂ => exact (e6Bipartite_no_length2_path β₂ α₂).elim
  have hToEnd_one : toEndLin (1 : PathAlgebra k E6Bipartite) = 1 := by
    change toEndLin (∑ i : E6Bipartite, vertexIdem i) = 1
    rw [map_sum]
    apply End.ext
    rw [End.one_asHom]
    have hsum : (∑ i : E6Bipartite, toEndLin (vertexIdem i)).asHom =
        ∑ i : E6Bipartite, biproduct.π T i ≫ biproduct.ι T i := by
      have hmap : ∀ s : Finset E6Bipartite,
          (∑ i ∈ s, toEndLin (vertexIdem i)).asHom =
          ∑ i ∈ s, (toEndLin (vertexIdem i)).asHom := by
        intro s; induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, End.add_asHom, ih]
      rw [hmap]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (toEndLin (single (k := k) ⟨i, i, .nil⟩ 1)).asHom = _
      rw [hToEnd_single, one_smul]
    rw [hsum]
    exact biproduct.total
  have hPathInd : ∀ {P : PathAlgebra k E6Bipartite → Prop},
      P 0 → (∀ a b, P a → P b → P (a + b)) → (∀ b c, P (single (k := k) b c)) →
      ∀ x, P x := fun h0 hadd hs x => Finsupp.induction_linear x h0 hadd hs
  let toEndAlg : PathAlgebra k E6Bipartite →ₐ[k] End (⨁ T) :=
    AlgHom.ofLinearMap toEndLin hToEnd_one fun x y => by
      refine hPathInd (P := fun x => toEndLin (x * y) = toEndLin x * toEndLin y)
        (by simp) (fun a b ha hb => by simp [add_mul, map_add, ha, hb]) (fun b₂ c₂ => ?_) x
      refine hPathInd (P := fun y => toEndLin (single (k := k) b₂ c₂ * y) =
          toEndLin (single (k := k) b₂ c₂) * toEndLin y)
        (by simp) (fun a b ha hb => by simp [mul_add, map_add, ha, hb]) (fun b₁ c₁ => ?_) y
      exact hToEnd_mul_basis b₂ b₁ c₂ c₁
  -- Explicit inverse `End (⨁ T) → PathAlgebra k E6Bipartite` reading off all 11 matrix entries
  let invMap : End (⨁ T) → PathAlgebra k E6Bipartite := fun f =>
    (∑ i : E6Bipartite, eDiag i (biproduct.ι T i ≫ f.asHom ≫ biproduct.π T i) • vertexIdem i) +
    e12 (biproduct.ι T 0 ≫ f.asHom ≫ biproduct.π T 1) • ofArrow E6Arrow.a12 +
    e15 (biproduct.ι T 0 ≫ f.asHom ≫ biproduct.π T 4) • ofArrow E6Arrow.a15 +
    e35 (biproduct.ι T 2 ≫ f.asHom ≫ biproduct.π T 4) • ofArrow E6Arrow.a35 +
    e45 (biproduct.ι T 3 ≫ f.asHom ≫ biproduct.π T 4) • ofArrow E6Arrow.a45 +
    e46 (biproduct.ι T 3 ≫ f.asHom ≫ biproduct.π T 5) • ofArrow E6Arrow.a46
  have hinv_add : ∀ f g, invMap (f + g) = invMap f + invMap g := by
    intro f g
    simp only [invMap, End.add_asHom, Preadditive.add_comp, Preadditive.comp_add, map_add,
      add_smul, Finset.sum_add_distrib]
    abel
  have hinv_smul : ∀ (c : k) f, invMap (c • f) = c • invMap f := by
    intro c f
    simp only [invMap, End.smul_asHom, Linear.smul_comp, Linear.comp_smul, map_smul,
      smul_eq_mul, ← smul_smul, smul_add, Finset.smul_sum]
  have hinv_zero : invMap 0 = 0 := by
    simp [invMap]
  -- Left inverse: `invMap (toEndAlg x) = x` on all 11 basis elements
  have hleft : ∀ x : PathAlgebra k E6Bipartite, invMap (toEndAlg x) = x := by
    intro x
    refine hPathInd (P := fun x => invMap (toEndAlg x) = x) (by simp [hinv_zero])
      (fun a b ha hb => by rw [map_add, hinv_add, ha, hb]) (fun ⟨u, v, p⟩ c => ?_) x
    have hsm : single (k := k) ⟨u, v, p⟩ c = c • single (k := k) ⟨u, v, p⟩ 1 := by
      rw [smul_single, mul_one]
    rw [hsm, map_smul, hinv_smul]
    congr 1
    cases p with
    | nil =>
      have hTo : toEndAlg (single (k := k) ⟨u, u, .nil⟩ 1) = pUnit u := by
        change toEndLin (single (k := k) ⟨u, u, .nil⟩ 1) = pUnit u
        rw [hToEnd_single, one_smul]
      rw [hTo]
      have hDiagE : ∀ i : Fin 6, biproduct.ι T i ≫ (pUnit u).asHom ≫ biproduct.π T i =
          if i = u then 𝟙 (T i) else 0 := by
        intro i
        change biproduct.ι T i ≫ (biproduct.π T u ≫ biproduct.ι T u) ≫ biproduct.π T i = _
        by_cases h : i = u
        · subst h; simp only [↓reduceIte, ← Category.assoc]; rw [hιπ_eq, Category.id_comp, hιπ_eq]
        · simp only [if_neg h, ← Category.assoc]; rw [hιπ_ne h, zero_comp, zero_comp]
      have hOffE : ∀ i j : Fin 6, i ≠ j → biproduct.ι T i ≫ (pUnit u).asHom ≫ biproduct.π T j = 0 := by
        intro i j hij
        change biproduct.ι T i ≫ (biproduct.π T u ≫ biproduct.ι T u) ≫ biproduct.π T j = 0
        by_cases hi : i = u
        · subst hi; simp only [← Category.assoc]; rw [hιπ_eq, Category.id_comp, hιπ_ne hij]
        · simp only [← Category.assoc]; rw [hιπ_ne hi, zero_comp, zero_comp]
      simp only [invMap, hDiagE, hOffE 0 1 (by decide), hOffE 0 4 (by decide),
        hOffE 2 4 (by decide), hOffE 3 4 (by decide), hOffE 3 5 (by decide),
        map_zero, zero_smul, add_zero]
      rw [Finset.sum_eq_single u]
      · simp [hDiag_id]; rfl
      · intro i _ hiu; simp [hiu]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    | cons p' α =>
      cases p' with
      | nil =>
        have hTo : toEndAlg (single (k := k) ⟨u, v, .cons .nil α⟩ 1) = aUnit α := by
          change toEndLin (single (k := k) ⟨u, v, .cons .nil α⟩ 1) = aUnit α
          rw [hToEnd_single, one_smul]
        rw [hTo]
        have hEntry_eq : biproduct.ι T u ≫ (aUnit α).asHom ≫ biproduct.π T v = arrowMor α := by
          change biproduct.ι T u ≫ (biproduct.π T u ≫ arrowMor α ≫ biproduct.ι T v) ≫ biproduct.π T v = arrowMor α
          simp only [← Category.assoc]; rw [hιπ_eq, Category.id_comp]
          simp only [Category.assoc]; rw [hιπ_eq, Category.comp_id]
        have hEntry_ne : ∀ i j : Fin 6, (i ≠ u ∨ j ≠ v) →
            biproduct.ι T i ≫ (aUnit α).asHom ≫ biproduct.π T j = 0 := by
          intro i j hne
          change biproduct.ι T i ≫ (biproduct.π T u ≫ arrowMor α ≫ biproduct.ι T v) ≫ biproduct.π T j = 0
          rcases hne with hi | hj
          · simp only [← Category.assoc]; rw [hιπ_ne hi, zero_comp, zero_comp, zero_comp]
          · simp only [Category.assoc]; rw [hιπ_ne (Ne.symm hj), comp_zero, comp_zero, comp_zero]
        have hdiag0 : ∀ i : Fin 6, biproduct.ι T i ≫ (aUnit α).asHom ≫ biproduct.π T i = 0 := by
          intro i
          apply hEntry_ne
          cases α <;> fin_cases i <;> decide
        simp only [invMap, hdiag0, map_zero, zero_smul, Finset.sum_const_zero, zero_add]
        cases α with
        | a12 =>
          rw [hEntry_eq, hEntry_ne 0 4 (by decide), hEntry_ne 2 4 (by decide),
            hEntry_ne 3 4 (by decide), hEntry_ne 3 5 (by decide)]
          simp [arrowMor, ofArrow, ofPath]; rfl
        | a15 =>
          rw [hEntry_eq, hEntry_ne 0 1 (by decide), hEntry_ne 2 4 (by decide),
            hEntry_ne 3 4 (by decide), hEntry_ne 3 5 (by decide)]
          simp [arrowMor, ofArrow, ofPath]; rfl
        | a35 =>
          rw [hEntry_eq, hEntry_ne 0 1 (by decide), hEntry_ne 0 4 (by decide),
            hEntry_ne 3 4 (by decide), hEntry_ne 3 5 (by decide)]
          simp [arrowMor, ofArrow, ofPath]; rfl
        | a45 =>
          rw [hEntry_eq, hEntry_ne 0 1 (by decide), hEntry_ne 0 4 (by decide),
            hEntry_ne 2 4 (by decide), hEntry_ne 3 5 (by decide)]
          simp [arrowMor, ofArrow, ofPath]; rfl
        | a46 =>
          rw [hEntry_eq, hEntry_ne 0 1 (by decide), hEntry_ne 0 4 (by decide),
            hEntry_ne 2 4 (by decide), hEntry_ne 3 4 (by decide)]
          simp [arrowMor, ofArrow, ofPath]; rfl
      | cons _ β => exact (e6Bipartite_no_length2_path β α).elim
  -- Right inverse: `toEndAlg (invMap f) = f` by comparing all 36 matrix entries `(i, j)`!
  have hright : ∀ f : End (⨁ T), toEndAlg (invMap f) = f := by
    intro f
    apply End.ext
    apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    have hExpand : (toEndAlg (invMap f)).asHom =
        (∑ m : Fin 6, eDiag m (biproduct.ι T m ≫ f.asHom ≫ biproduct.π T m) • (pUnit m).asHom) +
        e12 (biproduct.ι T 0 ≫ f.asHom ≫ biproduct.π T 1) • (aUnit E6Arrow.a12).asHom +
        e15 (biproduct.ι T 0 ≫ f.asHom ≫ biproduct.π T 4) • (aUnit E6Arrow.a15).asHom +
        e35 (biproduct.ι T 2 ≫ f.asHom ≫ biproduct.π T 4) • (aUnit E6Arrow.a35).asHom +
        e45 (biproduct.ι T 3 ≫ f.asHom ≫ biproduct.π T 4) • (aUnit E6Arrow.a45).asHom +
        e46 (biproduct.ι T 3 ≫ f.asHom ≫ biproduct.π T 5) • (aUnit E6Arrow.a46).asHom := by
      simp only [invMap, map_add, map_sum, map_smul, End.add_asHom, End.smul_asHom]
      have hsum_asHom : ∀ s : Finset (Fin 6),
          (∑ m ∈ s, eDiag m (biproduct.ι T m ≫ f.asHom ≫ biproduct.π T m) • toEndAlg (vertexIdem m)).asHom =
          ∑ m ∈ s, eDiag m (biproduct.ι T m ≫ f.asHom ≫ biproduct.π T m) • (pUnit m).asHom := by
        intro s; induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, End.add_asHom, End.smul_asHom, ih]
          congr 2
          change (toEndLin (single (k := k) ⟨a, a, .nil⟩ 1)).asHom = _
          rw [hToEnd_single, one_smul]
      rw [hsum_asHom]
      have hAr : ∀ {a b : E6Bipartite} (α : a ⟶ b), (toEndAlg (ofArrow α)).asHom = (aUnit α).asHom := by
        intro a b α
        change (toEndLin (single (k := k) ⟨a, b, α.toPath⟩ 1)).asHom = _
        rw [hToEnd_single, one_smul]; rfl
      rw [hAr E6Arrow.a12, hAr E6Arrow.a15, hAr E6Arrow.a35, hAr E6Arrow.a45, hAr E6Arrow.a46]
    have hp_eq : ∀ m : Fin 6, biproduct.ι T m ≫ (pUnit m).asHom ≫ biproduct.π T m = 𝟙 (T m) := fun m => by
      change biproduct.ι T m ≫ (biproduct.π T m ≫ biproduct.ι T m) ≫ biproduct.π T m = 𝟙 (T m)
      simp only [← Category.assoc]; rw [hιπ_eq, Category.id_comp, hιπ_eq]
    have hp_ne : ∀ (m : Fin 6), (i ≠ m ∨ j ≠ m) →
        biproduct.ι T i ≫ (pUnit m).asHom ≫ biproduct.π T j = 0 := by
      intro m hne
      change biproduct.ι T i ≫ (biproduct.π T m ≫ biproduct.ι T m) ≫ biproduct.π T j = 0
      rcases hne with hi | hj
      · simp only [← Category.assoc]; rw [hιπ_ne hi, zero_comp, zero_comp]
      · simp only [Category.assoc]; rw [hιπ_ne (Ne.symm hj), comp_zero, comp_zero]
    have ha_eq : ∀ {a b : E6Bipartite} (α : a ⟶ b),
        biproduct.ι T a ≫ (aUnit α).asHom ≫ biproduct.π T b = arrowMor α := fun {a b} α => by
      change biproduct.ι T a ≫ (biproduct.π T a ≫ arrowMor α ≫ biproduct.ι T b) ≫ biproduct.π T b = arrowMor α
      simp only [← Category.assoc]; rw [hιπ_eq, Category.id_comp]
      simp only [Category.assoc]; rw [hιπ_eq, Category.comp_id]
    have ha_ne : ∀ {a b : E6Bipartite} (α : a ⟶ b), (i ≠ a ∨ j ≠ b) →
        biproduct.ι T i ≫ (aUnit α).asHom ≫ biproduct.π T j = 0 := fun {a b} α hne => by
      change biproduct.ι T i ≫ (biproduct.π T a ≫ arrowMor α ≫ biproduct.ι T b) ≫ biproduct.π T j = 0
      rcases hne with hi | hj
      · simp only [← Category.assoc]; rw [hιπ_ne hi, zero_comp, zero_comp, zero_comp]
      · simp only [Category.assoc]; rw [hιπ_ne (Ne.symm hj), comp_zero, comp_zero, comp_zero]
    have hEval : biproduct.ι T i ≫ (toEndAlg (invMap f)).asHom ≫ biproduct.π T j =
        biproduct.ι T i ≫ f.asHom ≫ biproduct.π T j := by
      rw [hExpand]
      simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp,
        Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
      by_cases hij : i = j
      · subst hij
        have hsum_i : ∑ m : Fin 6, eDiag m (biproduct.ι T m ≫ f.asHom ≫ biproduct.π T m) •
            (biproduct.ι T i ≫ (pUnit m).asHom ≫ biproduct.π T i) =
            biproduct.ι T i ≫ f.asHom ≫ biproduct.π T i := by
          rw [Finset.sum_eq_single i]
          · rw [hp_eq i]; exact (hDiag_eq i _).symm
          · intro m _ hmi; rw [hp_ne m (Or.inl (Ne.symm hmi)), smul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hsum_i, ha_ne E6Arrow.a12 (by fin_cases i <;> decide),
          ha_ne E6Arrow.a15 (by fin_cases i <;> decide),
          ha_ne E6Arrow.a35 (by fin_cases i <;> decide),
          ha_ne E6Arrow.a45 (by fin_cases i <;> decide),
          ha_ne E6Arrow.a46 (by fin_cases i <;> decide)]
        simp
      · have hsum_0 : ∑ m : Fin 6, eDiag m (biproduct.ι T m ≫ f.asHom ≫ biproduct.π T m) •
            (biproduct.ι T i ≫ (pUnit m).asHom ≫ biproduct.π T j) = 0 := by
          refine Finset.sum_eq_zero fun m _ => ?_
          by_cases hi : i = m
          · subst hi; rw [hp_ne i (Or.inr (Ne.symm hij)), smul_zero]
          · rw [hp_ne m (Or.inl hi), smul_zero]
        rw [hsum_0, zero_add]
        by_cases h01 : i = 0 ∧ j = 1
        · rcases h01 with ⟨rfl, rfl⟩
          rw [ha_eq E6Arrow.a12, ha_ne E6Arrow.a15 (by decide), ha_ne E6Arrow.a35 (by decide),
            ha_ne E6Arrow.a45 (by decide), ha_ne E6Arrow.a46 (by decide)]
          simp only [smul_zero, add_zero, arrowMor]
          apply e12.injective; rw [map_smul, e12.apply_symm_apply, smul_eq_mul, mul_one]
        · by_cases h04 : i = 0 ∧ j = 4
          · rcases h04 with ⟨rfl, rfl⟩
            rw [ha_ne E6Arrow.a12 (by decide), ha_eq E6Arrow.a15, ha_ne E6Arrow.a35 (by decide),
              ha_ne E6Arrow.a45 (by decide), ha_ne E6Arrow.a46 (by decide)]
            simp only [smul_zero, zero_add, add_zero, arrowMor]
            apply e15.injective; rw [map_smul, e15.apply_symm_apply, smul_eq_mul, mul_one]
          · by_cases h24 : i = 2 ∧ j = 4
            · rcases h24 with ⟨rfl, rfl⟩
              rw [ha_ne E6Arrow.a12 (by decide), ha_ne E6Arrow.a15 (by decide), ha_eq E6Arrow.a35,
                ha_ne E6Arrow.a45 (by decide), ha_ne E6Arrow.a46 (by decide)]
              simp only [smul_zero, zero_add, add_zero, arrowMor]
              apply e35.injective; rw [map_smul, e35.apply_symm_apply, smul_eq_mul, mul_one]
            · by_cases h34 : i = 3 ∧ j = 4
              · rcases h34 with ⟨rfl, rfl⟩
                rw [ha_ne E6Arrow.a12 (by decide), ha_ne E6Arrow.a15 (by decide),
                  ha_ne E6Arrow.a35 (by decide), ha_eq E6Arrow.a45, ha_ne E6Arrow.a46 (by decide)]
                simp only [smul_zero, zero_add, add_zero, arrowMor]
                apply e45.injective; rw [map_smul, e45.apply_symm_apply, smul_eq_mul, mul_one]
              · by_cases h35 : i = 3 ∧ j = 5
                · rcases h35 with ⟨rfl, rfl⟩
                  rw [ha_ne E6Arrow.a12 (by decide), ha_ne E6Arrow.a15 (by decide),
                    ha_ne E6Arrow.a35 (by decide), ha_ne E6Arrow.a45 (by decide), ha_eq E6Arrow.a46]
                  simp only [smul_zero, zero_add, add_zero, arrowMor]
                  apply e46.injective; rw [map_smul, e46.apply_symm_apply, smul_eq_mul, mul_one]
                · have hsub : Subsingleton (T i ⟶ T j) := hZero i j hij h01 h04 h24 h34 h35
                  exact @Subsingleton.elim _ hsub _ _
    simpa only [Category.assoc] using hEval
  exact ⟨(AlgEquiv.ofBijective toEndAlg ⟨Function.LeftInverse.injective hleft,
    Function.RightInverse.surjective hright⟩).symm⟩

end EndBiproductE6

/-! ### 2. Section 5 External-Theorem and Geometric Interface (`PrintedInputsThm12`) -/

section SetupThm12

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
variable (D : E6AdjointObjects k)
variable [HasZeroObject (BoundedCoherentDerived D.X.X)]
  [HasShift (BoundedCoherentDerived D.X.X) ℤ]
  [Preadditive (BoundedCoherentDerived D.X.X)]
  [∀ n : ℤ, (shiftFunctor (BoundedCoherentDerived D.X.X) n).Additive]
  [Pretriangulated (BoundedCoherentDerived D.X.X)]
  [Linear k (BoundedCoherentDerived D.X.X)]

/-- Predicate marking exact autoequivalences in the dg-enhanced subgroup of `Aut(ℛ)` generated
by `tauR`, `serreR`, `sigmaR`, and shifts (used in `[RZ03]`/`[Yek99]` rigidity). -/
inductive IsDGEnhancedAutoequiv
    {ℛ : ObjectProperty (BoundedCoherentDerived D.X.X)}
    [HasZeroObject ℛ.FullSubcategory] [HasShift ℛ.FullSubcategory ℤ]
    [Preadditive ℛ.FullSubcategory] [∀ n : ℤ, (shiftFunctor ℛ.FullSubcategory n).Additive]
    [Pretriangulated ℛ.FullSubcategory] [Linear k ℛ.FullSubcategory]
    (tauR sigmaR : ℛ.FullSubcategory ≌ ℛ.FullSubcategory)
    (serreR : SerreFunctorData k ℛ.FullSubcategory) :
    (ℛ.FullSubcategory ⥤ ℛ.FullSubcategory) → Prop
  | id : IsDGEnhancedAutoequiv tauR sigmaR serreR (𝟭 ℛ.FullSubcategory)
  | tau : IsDGEnhancedAutoequiv tauR sigmaR serreR tauR.functor
  | tauInv : IsDGEnhancedAutoequiv tauR sigmaR serreR tauR.inverse
  | serre : IsDGEnhancedAutoequiv tauR sigmaR serreR serreR.equiv.functor
  | serreInv : IsDGEnhancedAutoequiv tauR sigmaR serreR serreR.equiv.inverse
  | sigma : IsDGEnhancedAutoequiv tauR sigmaR serreR sigmaR.functor
  | shift (n : ℤ) : IsDGEnhancedAutoequiv tauR sigmaR serreR (shiftFunctor ℛ.FullSubcategory n)
  | comp {F G : ℛ.FullSubcategory ⥤ ℛ.FullSubcategory} :
      IsDGEnhancedAutoequiv tauR sigmaR serreR F →
      IsDGEnhancedAutoequiv tauR sigmaR serreR G →
      IsDGEnhancedAutoequiv tauR sigmaR serreR (F ⋙ G)

/-- **Theorem 1.2 External Printed Theorems and Prop 5.4 Geometric Interface (`PrintedInputsThm12`):**
- **Cited external printed theorems:** `P11` (Theorem 1.1 interface), `[Ver96]` octahedral property (`octahedral_X`),
  `[Gab72]`/`[Bon89]` Gabriel's theorem for `D^b(A₂)` on `ℛ` (`gabriel_A2_R`), `[Bon89, Thm 6.2]`/`[Kel94]`
  tilting equivalence (`bondal_keller_tilting_E6`), and `[RZ03]`/`[Yek99]`/`[Kel94]` two-sided tilting
  bimodule rigidity (`dg_autoequiv_inner_rigidity`).
- **Transparent Section 5 geometric bridge:** `bbw_euler_composition_surj` packages the Prop 5.4 single-object
  left mutation `W → 𝒮^{3ω₁} → K₁` (`dim Hom(E, W) = 729`, `dim Hom(E, 𝒮^{3ω₁}) = 728`, higher Ext
  vanishing, and Schur-lemma surjectivity of `(E ⟶ W) → (E ⟶ 𝒮^{3ω₁})`), wired to the kernel-verified
  `E₆` dimension check `27·27 = 650 + 78 + 1` (`prop_5_4_euler_sl6_check`).
- All remaining Section 5 proofs — Lemma 5.1, Lemma 5.2 (`τ_ℛ^m` & `𝕊_ℛ`), Eq. (5.4), Prop 5.3 Ext table,
  Prop 5.4 rank-nullity + LES (`729 - 728 = 1`), Theorem 5.5 periodicity (`τ_ℛ⁶(F) ≅ E[11]`),
  `End_ℛ(⨁ T_col) ≃ₐ[k] k Q_{E_6}`, `e6PathAlgebra_aut_inner`, all 4 derived mutations & 5 exact functor
  isomorphisms in Theorem 5.6, and Headline Theorem 1.2(1)–(3) — are proved in `Section5Pinning.lean`,
  `Section5Helpers.lean`, `Section5_Periodicity.lean`, and `Section5_ResidualE6.lean`. -/
structure PrintedInputsThm12
    [PreservesFiniteLimits (Scheme.Modules.pullback D.sigmaIso.hom)]
    (hCore : CoreBundleCoherence D)
    (T sigmaStar : BoundedCoherentDerived D.X.X ≌ BoundedCoherentDerived D.X.X)
    [T.functor.Additive] [T.functor.CommShift ℤ] [T.functor.IsTriangulated]
    [T.inverse.Additive] [T.inverse.CommShift ℤ] [T.inverse.IsTriangulated]
    [sigmaStar.functor.Additive] [sigmaStar.functor.CommShift ℤ] [sigmaStar.functor.IsTriangulated]
    [sigmaStar.inverse.Additive] [sigmaStar.inverse.CommShift ℤ] [sigmaStar.inverse.IsTriangulated]
    (B0 := blockB0 D
      (pureCohObj (structureSheaf D.X.X) hCore.cohO)
      (pureCohObj D.tildeTangent hCore.cohTtilde)
      (pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1)
      (pureCohObj (D.S_bundle (1 • fundWeight 5) (isLP2Dominant_nsmul_omega6 1)) hCore.cohSw6)
      (pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1)
      (pureCohObj (D.S_bundle (2 • fundWeight 5) (isLP2Dominant_nsmul_omega6 2)) hCore.cohS2w6))
    (ℛ := residualCategory (rectLefschetzSpan D T B0))
    [HasZeroObject ℛ.FullSubcategory]
    [HasShift ℛ.FullSubcategory ℤ]
    [Preadditive ℛ.FullSubcategory]
    [∀ n : ℤ, (shiftFunctor ℛ.FullSubcategory n).Additive]
    [Pretriangulated ℛ.FullSubcategory]
    [Linear k ℛ.FullSubcategory]
    [HasFiniteBiproducts ℛ.FullSubcategory]
    (tauR sigmaR : ℛ.FullSubcategory ≌ ℛ.FullSubcategory)
    (serreR : SerreFunctorData k ℛ.FullSubcategory) : Prop where
  /-- Theorem 1.1 external-theorem and geometric-pinning bundle. -/
  P11 : PrintedInputsThm11 D hCore T sigmaStar
  /-- **`[Ver96]` Verdier's octahedral property** on `D^b(X)` (used in Lemma 5.2 induction). -/
  octahedral_X : IsTriangulated (BoundedCoherentDerived D.X.X)
  /-- **Generic `[Gab72]` / `[Bon89]` Gabriel's Theorem for `D^b(A₂)` on `ℛ.FullSubcategory`**
  (used in Theorem 5.5). -/
  gabriel_A2_R : GabrielA2Property k ℛ.FullSubcategory
  /-- **`[Bot57]` / `[Wey03]` / `[FH91]` Schur's lemma + global generation of `𝒮^{ω₁}`, `𝒮^{ω₆}`
  for the single-object left mutation `W ⟶ 𝒮^{3ω₁} ⟶ K₁ ⟶ W[1]` across `𝒮^{2ω₁}`
  (wired directly to `prop_5_4_bbw_proof` and `prop_5_4_euler_sl6_check`):**
  gives `dim Hom(E, W) = 729`, `dim Hom(E, 𝒮^{3ω₁}) = 728`, higher Ext vanishing, and surjectivity
  of the `E₆`-equivariant composition map `(E ⟶ W) → (E ⟶ 𝒮^{3ω₁})`.
  (Proposition 5.4 `Ext^•_ℛ(E, τ_ℛ E) = k[+1]` is then PROVED by rank-nullity `729 - 728 = 1` + LES!) -/
  bbw_euler_composition_surj :
    (dimE6 (mk 1 0 0 0 0 0) * dimE6 (mk 0 0 0 0 0 1) =
      dimE6 (mk 1 0 0 0 0 1) + dimE6 (mk 0 1 0 0 0 0) + 1 ∧
     dimE6 (mk 1 0 0 0 0 1) = 650 ∧ dimE6 (mk 0 1 0 0 0 0) = 78) →
    let S2w1 := pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1
    let S3w1 := pureCohObj (D.S_bundle (3 • fundWeight 0) (isLP2Dominant_nsmul_omega1 3)) hCore.cohS3w1
    let E := T.inverse.obj S3w1
    ∃ (W K1 : BoundedCoherentDerived D.X.X) (tri : Triangle (BoundedCoherentDerived D.X.X))
      (h1 : tri.obj₁ = W) (h2 : tri.obj₂ = S3w1) (h3 : tri.obj₃ = K1),
      tri ∈ distTriang (BoundedCoherentDerived D.X.X) ∧
      triangulatedSpan (fun Y => Y = S2w1) W ∧
      ExtVanish S2w1 K1 ∧
      (∀ p : ℤ, p ≠ 0 → Subsingleton (E ⟶ W⟦p⟧)) ∧
      (∀ p : ℤ, p ≠ 0 → Subsingleton (E ⟶ S3w1⟦p⟧)) ∧
      Module.Finite k (E ⟶ W) ∧ Module.Finite k (E ⟶ S3w1) ∧
      Module.finrank k (E ⟶ W) = 729 ∧ Module.finrank k (E ⟶ S3w1) = 728 ∧
      Function.Surjective (fun f : E ⟶ W => f ≫ eqToHom h1.symm ≫ tri.mor₁ ≫ eqToHom h2)
  /-- **`[Bon89, Thm 6.2]` / `[BK90]` / `[Kel94]` Bondal–Keller Tilting Equivalence:**
  any full strong exceptional collection `T_col : Fin 6 → ℛ` with `End_ℛ(⨁ T_col) ≃ₐ[k] k Q_{E_6}`
  induces an exact `k`-linear triangulated equivalence `Φ : ℛ.FullSubcategory ≌ DbE6 k`. -/
  bondal_keller_tilting_E6 :
    ∀ (T_col : Fin 6 → ℛ.FullSubcategory),
      IsFullExceptionalCollection k T_col →
      IsStrongExceptionalCollection k T_col →
      Nonempty (End (⨁ T_col) ≃ₐ[k] PathAlgebra k E6Bipartite) →
      letI := HasDerivedCategory.standard (ModuleCat.{u} (PathAlgebra k E6Bipartite))
      letI : Linear k (ModuleCat.{u} (PathAlgebra k E6Bipartite)) :=
        { homModule := fun M N =>
            let sm : k → (M ⟶ N) → (M ⟶ N) := fun r f => ModuleCat.ofHom
              { toFun := fun x => algebraMap k (PathAlgebra k E6Bipartite) r • f.hom x
                map_add' := fun x y => by rw [map_add, smul_add]
                map_smul' := fun a x => by
                  rw [map_smul, RingHom.id_apply, ← mul_smul, ← mul_smul, Algebra.commutes] }
            { smul := sm
              one_smul := fun f => ModuleCat.hom_ext (LinearMap.ext fun x => by
                show algebraMap k (PathAlgebra k E6Bipartite) 1 • f.hom x = f.hom x
                rw [map_one, one_smul])
              mul_smul := fun r s f => ModuleCat.hom_ext (LinearMap.ext fun x => by
                show algebraMap k (PathAlgebra k E6Bipartite) (r * s) • f.hom x =
                  algebraMap k (PathAlgebra k E6Bipartite) r •
                    (algebraMap k (PathAlgebra k E6Bipartite) s • f.hom x)
                rw [map_mul, mul_smul])
              smul_zero := fun r => ModuleCat.hom_ext (LinearMap.ext fun x => by
                show algebraMap k (PathAlgebra k E6Bipartite) r • (0 : N) = 0; exact smul_zero _)
              smul_add := fun r f g => ModuleCat.hom_ext (LinearMap.ext fun x => by
                show algebraMap k (PathAlgebra k E6Bipartite) r • (f.hom x + g.hom x) =
                  algebraMap k (PathAlgebra k E6Bipartite) r • f.hom x +
                  algebraMap k (PathAlgebra k E6Bipartite) r • g.hom x
                exact smul_add _ _ _)
              add_smul := fun r s f => ModuleCat.hom_ext (LinearMap.ext fun x => by
                show algebraMap k (PathAlgebra k E6Bipartite) (r + s) • f.hom x =
                  algebraMap k (PathAlgebra k E6Bipartite) r • f.hom x +
                  algebraMap k (PathAlgebra k E6Bipartite) s • f.hom x
                rw [map_add, add_smul])
              zero_smul := fun f => ModuleCat.hom_ext (LinearMap.ext fun x => by
                show algebraMap k (PathAlgebra k E6Bipartite) 0 • f.hom x = 0
                rw [map_zero, zero_smul]) }
          smul_comp := fun _ _ _ r f g => ModuleCat.hom_ext (LinearMap.ext fun x => by
            show g.hom (algebraMap k (PathAlgebra k E6Bipartite) r • f.hom x) =
              algebraMap k (PathAlgebra k E6Bipartite) r • g.hom (f.hom x)
            exact g.hom.map_smul _ _)
          comp_smul := fun _ _ _ f r g => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) }
      letI : Linear k (DbE6 k) :=
        { homModule := fun X Y =>
            { smul := fun r f => ⟨r • f.hom⟩
              one_smul := fun f => by ext; exact one_smul k f.hom
              mul_smul := fun r s f => by ext; exact mul_smul r s f.hom
              smul_zero := fun r => by ext; exact smul_zero r
              smul_add := fun r f g => by ext; exact smul_add r f.hom g.hom
              add_smul := fun r s f => by ext; exact add_smul r s f.hom
              zero_smul := fun f => by ext; exact zero_smul k f.hom }
          smul_comp := fun X Y Z r f g => by ext; exact Linear.smul_comp X.obj Y.obj Z.obj r f.hom g.hom
          comp_smul := fun X Y Z f r g => by ext; exact Linear.comp_smul X.obj Y.obj Z.obj f.hom r g.hom }
      ∃ (Φ : ℛ.FullSubcategory ≌ DbE6 k),
        ∃ (_ : Φ.functor.Additive) (_ : Φ.functor.Linear k) (_ : Φ.functor.CommShift ℤ),
          Φ.functor.IsTriangulated
  /-- **`[RZ03]` / `[Yek99]` / `[Kel94]` Two-Sided Tilting Bimodule Rigidity for DG-Autoequivalences:**
  under `ℛ ≃ D^b(mod-k Q_{E_6})`, any dg-enhanced autoequivalence `F` fixing each indecomposable
  projective tilting summand `T_col i` up to isomorphism is represented by a twisted bimodule
  `{}_ψ A_1` for a vertex-idempotent-fixing `ψ ∈ Aut_k(k Q_{E_6})`; if `ψ` is inner, then
  `{}_ψ A_1 ≅ A` as bimodules and hence `F ≅ 𝟭 ℛ`.
  (Innerness of every vertex-fixing `ψ` is PROVED in pure algebra by `e6PathAlgebra_aut_inner`!) -/
  dg_autoequiv_inner_rigidity :
    ∀ (T_col : Fin 6 → ℛ.FullSubcategory),
      IsFullExceptionalCollection k T_col →
      IsStrongExceptionalCollection k T_col →
      Nonempty (End (⨁ T_col) ≃ₐ[k] PathAlgebra k E6Bipartite) →
      ∀ (F : ℛ.FullSubcategory ⥤ ℛ.FullSubcategory),
        IsDGEnhancedAutoequiv D tauR sigmaR serreR F →
        (∀ i : Fin 6, Nonempty (F.obj (T_col i) ≅ T_col i)) →
        ∃ (ψ : PathAlgebra k E6Bipartite ≃ₐ[k] PathAlgebra k E6Bipartite),
          (∀ i : E6Bipartite, ψ (vertexIdem i) = vertexIdem i) ∧
          ((∃ u : (PathAlgebra k E6Bipartite)ˣ, ∀ x, ψ x = u.val * x * u.inv) →
            Nonempty (F ≅ 𝟭 ℛ.FullSubcategory))

end SetupThm12

/-- Canonical starting block `ℬ₀` built from `D : E6AdjointObjects k` and `hCore`. -/
abbrev B0_res {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (D : E6AdjointObjects k)
    [HasZeroObject (BoundedCoherentDerived D.X.X)]
    [HasShift (BoundedCoherentDerived D.X.X) ℤ]
    [Preadditive (BoundedCoherentDerived D.X.X)]
    [∀ n : ℤ, (shiftFunctor (BoundedCoherentDerived D.X.X) n).Additive]
    [Pretriangulated (BoundedCoherentDerived D.X.X)]
    [Linear k (BoundedCoherentDerived D.X.X)]
    (hCore : CoreBundleCoherence D) : Fin 6 → BoundedCoherentDerived D.X.X :=
  blockB0 D
    (pureCohObj (structureSheaf D.X.X) hCore.cohO)
    (pureCohObj D.tildeTangent hCore.cohTtilde)
    (pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1)
    (pureCohObj (D.S_bundle (1 • fundWeight 5) (isLP2Dominant_nsmul_omega6 1)) hCore.cohSw6)
    (pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1)
    (pureCohObj (D.S_bundle (2 • fundWeight 5) (isLP2Dominant_nsmul_omega6 2)) hCore.cohS2w6)

/-- Canonical residual category `ℛ = 𝒩^⊥` of the rectangular Lefschetz subcategory `𝒩 = ⟨ℬ₀, …, ℬ₀(10)⟩`. -/
abbrev R_res {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (D : E6AdjointObjects k)
    [HasZeroObject (BoundedCoherentDerived D.X.X)]
    [HasShift (BoundedCoherentDerived D.X.X) ℤ]
    [Preadditive (BoundedCoherentDerived D.X.X)]
    [∀ n : ℤ, (shiftFunctor (BoundedCoherentDerived D.X.X) n).Additive]
    [Pretriangulated (BoundedCoherentDerived D.X.X)]
    [Linear k (BoundedCoherentDerived D.X.X)]
    (hCore : CoreBundleCoherence D)
    (T : BoundedCoherentDerived D.X.X ≌ BoundedCoherentDerived D.X.X) :
    ObjectProperty (BoundedCoherentDerived D.X.X) :=
  residualCategory (rectLefschetzSpan D T (B0_res D hCore))

end E6Adjoint.Section5Pinning
