-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 0.01. Coherence of locally free modules of finite rank.
module

public import E6Adjoint.Foundations.GluedVectorBundle

@[expose] public section

/-!
# Coherence of locally free modules of finite rank

On a scheme with coherent structure sheaf, the solutions of a finite system
of homogeneous linear equations are locally finitely generated. Apply this
to the coordinates of a tuple of sections in a local frame.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace E6Adjoint.Bundles

universe u

variable {X : Scheme.{u}} {M : X.Modules} {r m p : ℕ} {U V W : X.Opens}

namespace CoherentFree

/-- Evaluate a row of coefficients on an open where the unknowns are defined. -/
def row (hVU : V ≤ U) (s : Fin m → Γ(X, U)) (a : Fin m → Γ(X, V)) : Γ(X, V) :=
  ∑ i, a i * res hVU (s i)

lemma res_row (hWV : W ≤ V) (hVU : V ≤ U) (s : Fin m → Γ(X, U)) (a : Fin m → Γ(X, V)) :
    res hWV (row hVU s a) = row (hWV.trans hVU) s (fun i => res hWV (a i)) := by
  simp only [row, map_sum, map_mul, res_comp]

/-- Substituting a linear combination into an equation amounts to evaluating
the equation on each generator and taking the same linear combination. -/
lemma row_subst (hWV : W ≤ V) (hVU : V ≤ U) (s : Fin m → Γ(X, U))
    (B : Fin p → Fin m → Γ(X, V)) (c : Fin p → Γ(X, W)) :
    row (hWV.trans hVU) s (fun i => row hWV (fun j => B j i) c) =
      row hWV (fun j => row hVU s (B j)) c := by
  simp only [row, map_sum, map_mul, res_comp, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- Coherence of the structure sheaf gives local generators for one equation. -/
lemma single_row (hO : IsCoherent (structureSheaf X)) (s : Fin m → Γ(X, U))
    (x : X) (hx : x ∈ U) :
    ∃ (V : X.Opens) (_ : x ∈ V) (hVU : V ≤ U) (p : ℕ) (B : Fin p → Fin m → Γ(X, V)),
      (∀ j, row hVU s (B j) = 0) ∧
      ∀ (W : X.Opens) (hWV : W ≤ V) (a : Fin m → Γ(X, W)),
        row (hWV.trans hVU) s a = 0 →
        ∀ y : W, ∃ (D : X.Opens) (_ : y.1 ∈ D) (hDW : D ≤ W) (c : Fin p → Γ(X, D)),
          ∀ i, res hDW (a i) = row (hDW.trans hWV) (fun j => B j i) c :=
  hO.2 U m s x hx

/-- A finite system of scalar equations has locally finitely generated kernel.
After solving the first equation, solve the remaining equations in the
coefficients of its local generators. Both steps may shrink the open. -/
theorem local_kernel (hO : IsCoherent (structureSheaf X))
    (A : Fin r → Fin m → Γ(X, U)) (x : X) (hx : x ∈ U) :
    ∃ (V : X.Opens) (_ : x ∈ V) (hVU : V ≤ U) (p : ℕ) (B : Fin p → Fin m → Γ(X, V)),
      (∀ j k, row hVU (A k) (B j) = 0) ∧
      ∀ (W : X.Opens) (hWV : W ≤ V) (a : Fin m → Γ(X, W)),
        (∀ k, row (hWV.trans hVU) (A k) a = 0) →
        ∀ y : W, ∃ (D : X.Opens) (_ : y.1 ∈ D) (hDW : D ≤ W) (c : Fin p → Γ(X, D)),
          ∀ i, res hDW (a i) = row (hDW.trans hWV) (fun j => B j i) c := by
  induction r generalizing m U with
  | zero =>
    refine ⟨U, hx, le_rfl, m, fun j i => if j = i then 1 else 0,
      fun _ k => Fin.elim0 k, ?_⟩
    intro W hWU a _ y
    refine ⟨W, y.2, le_rfl, a, fun i => ?_⟩
    simp [row, apply_ite]
  | succ r ih =>
    obtain ⟨V, hxV, hVU, p, B, hB, genB⟩ := single_row hO (A 0) x hx
    let T : Fin r → Fin p → Γ(X, V) := fun k j => row hVU (A k.succ) (B j)
    obtain ⟨Z, hxZ, hZV, q, C, hC, genC⟩ := ih T hxV
    refine ⟨Z, hxZ, hZV.trans hVU, q, fun l i => row hZV (fun j => B j i) (C l), ?_, ?_⟩
    · intro l k
      rw [row_subst]
      cases k using Fin.cases with
      | zero =>
        simp only [hB]
        simp [row]
      | succ k => exact hC l k
    · intro W hWZ a ha y
      obtain ⟨D, hyD, hDW, c, hc⟩ := genB W (hWZ.trans hZV) a (ha 0) y
      have hcT : ∀ k, row ((hDW.trans hWZ).trans hZV) (T k) c = 0 := by
        intro k
        unfold T
        rw [← row_subst, ← funext hc, ← res_row hDW (hWZ.trans (hZV.trans hVU)),
          ha k.succ, map_zero]
      obtain ⟨E, hyE, hED, d, hd⟩ := genC D (hDW.trans hWZ) c hcT ⟨y.1, hyD⟩
      refine ⟨E, hyE, hED.trans hDW, d, fun i => ?_⟩
      rw [← res_comp hED hDW, hc i, res_row, funext hd]
      exact row_subst ((hED.trans hDW).trans hWZ) hZV (fun j => B j i) C d

/-- Restriction of module sections, semilinear over restriction of functions. -/
abbrev restrict (M : X.Modules) (hVU : V ≤ U) : Γ(M, U) →ₛₗ[res hVU] Γ(M, V) :=
  M.val.restrictₛₗ (homOfLE hVU).op

lemma restrict_comp (hWV : W ≤ V) (hVU : V ≤ U) (t : Γ(M, U)) :
    restrict M hWV (restrict M hVU t) = restrict M (hWV.trans hVU) t :=
  (M.val.map_comp_apply (homOfLE hVU).op (homOfLE hWV).op t).symm

/-- Coordinates restrict along with a frame. -/
lemma restrict_coords (hVU : V ≤ U)
    (b : Module.Basis (Fin r) Γ(X, U) Γ(M, U)) (b' : Module.Basis (Fin r) Γ(X, V) Γ(M, V))
    (hb : ∀ k, restrict M hVU (b k) = b' k) (t : Γ(M, U)) :
    b'.equivFun (restrict M hVU t) = fun k => res hVU (b.equivFun t k) := by
  apply b'.equivFun.symm.injective
  rw [b'.equivFun.symm_apply_apply, b'.equivFun_symm_apply]
  conv_lhs => rw [← b.sum_equivFun t]
  simp only [map_sum, map_smulₛₗ, hb]

/-- In a compatible pair of bases, a relation on a smaller open is exactly a
solution of the system given by the coordinates on the larger open. -/
lemma relation_iff (hWV : W ≤ V) (hVU : V ≤ U)
    (b : Module.Basis (Fin r) Γ(X, V) Γ(M, V)) (b' : Module.Basis (Fin r) Γ(X, W) Γ(M, W))
    (hb : ∀ k, restrict M hWV (b k) = b' k) (s : Fin m → Γ(M, U)) (a : Fin m → Γ(X, W)) :
    (∑ i, a i • restrict M (hWV.trans hVU) (s i)) = 0 ↔
      ∀ k, row hWV (fun i => b.equivFun (restrict M hVU (s i)) k) a = 0 := by
  have coords (i : Fin m) : b'.equivFun (restrict M (hWV.trans hVU) (s i)) =
      fun k => res hWV (b.equivFun (restrict M hVU (s i)) k) := by
    rw [← restrict_comp hWV hVU]
    exact restrict_coords hWV b b' hb _
  rw [← b'.equivFun.injective.eq_iff, funext_iff]
  simp only [map_sum, map_smul, coords, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    map_zero, Pi.zero_apply, row]

end CoherentFree

open CoherentFree

theorem IsLocallyFreeOfRank.locallyFiniteType (hM : IsLocallyFreeOfRank M r) :
    IsLocallyFiniteTypeOn M ⊤ := by
  intro x _
  obtain ⟨U, hx, e, h⟩ := hM x
  refine ⟨U, hx, le_top, r, e, fun W hWU t y => ?_⟩
  obtain ⟨b, hb⟩ := h W hWU
  refine ⟨W, y.2, le_rfl, b.equivFun t, ?_⟩
  exact (M.val.map_id_apply _ t).trans ((b.sum_equivFun t).symm.trans
    (Finset.sum_congr rfl fun i _ => congrArg (b.equivFun t i • ·) (hb i)))

/-- Every locally free module of finite rank over a coherent structure sheaf
is coherent. No Noetherian hypothesis on the scheme is needed. -/
theorem isCoherent_of_isLocallyFreeOfRank (hO : IsCoherent (structureSheaf X))
    (hM : IsLocallyFreeOfRank M r) : IsCoherent M := by
  refine ⟨hM.locallyFiniteType, ?_⟩
  intro U m s x hx
  obtain ⟨T, hxT, e, he⟩ := hM x
  let V := U ⊓ T
  have hVU : V ≤ U := inf_le_left
  have hVT : V ≤ T := inf_le_right
  obtain ⟨b, hb⟩ := he V hVT
  let A : Fin r → Fin m → Γ(X, V) := fun k i => b.equivFun (restrict M hVU (s i)) k
  have hA (W : X.Opens) (hWV : W ≤ V) (a : Fin m → Γ(X, W)) :
      (∑ i, a i • restrict M (hWV.trans hVU) (s i)) = 0 ↔
        ∀ k, row hWV (A k) a = 0 := by
    obtain ⟨b', hb'⟩ := he W (hWV.trans hVT)
    refine relation_iff hWV hVU b b' ?_ s a
    intro k
    exact (congrArg (restrict M hWV) (hb k)).trans
      ((restrict_comp hWV hVT (e k)).trans (hb' k).symm)
  obtain ⟨Z, hxZ, hZV, p, B, hB, genB⟩ := local_kernel hO A x ⟨hx, hxT⟩
  refine ⟨Z, hxZ, hZV.trans hVU, p, B, fun j => (hA Z hZV (B j)).mpr (hB j), ?_⟩
  intro W hWZ a ha
  exact genB W hWZ a ((hA W (hWZ.trans hZV) a).mp ha)

/-- The trivial rank-two bundle on the rational point is coherent. -/
theorem trivialBundle_SpecQ_rank2_coherent :
    IsCoherent (CocycleData.gluedVectorBundle (CocycleData.trivial (Spec (.of ℚ)) 2)) :=
  isCoherent_of_isLocallyFreeOfRank O_SpecQ_coherent trivialBundle_SpecQ_rank2_locallyFree

/-- The example has nonzero global sections, via the single trivializing chart. -/
theorem trivialBundle_SpecQ_rank2_nontrivial :
    Nontrivial Γ(CocycleData.gluedVectorBundle (CocycleData.trivial (Spec (.of ℚ)) 2), ⊤) := by
  let e : Γ(Spec (.of ℚ), ⊤) ≃+* ℚ := (Scheme.ΓSpecIso (.of ℚ)).commRingCatIsoToRingEquiv
  let _ : Nontrivial Γ(Spec (.of ℚ), ⊤) := e.surjective.nontrivial
  let C := CocycleData.trivial (Spec (.of ℚ)) 2
  exact (C.localTrivialization PUnit.unit (V := ⊤) le_rfl).surjective.nontrivial

end E6Adjoint.Bundles
