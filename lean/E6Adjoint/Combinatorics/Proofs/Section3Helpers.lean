-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Combinatorics.Proofs.Graded
public import E6Adjoint.Combinatorics.Proofs.Backward
public import E6Adjoint.Combinatorics.Proofs.Blocks
public import E6Adjoint.Combinatorics.Proofs.Koszul
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Pure Combinatorial Helper Lemmas for Sections 3 & 4 (Zero Category/Scheme Variables in Scope)

Keeping all finite `decide +kernel` computations in this pure-combinatorics module ensures
`Section3_Exceptionality.lean` and `Section4_Fullness.lean` compile in a few seconds with
zero `whnf` heartbeat blowups.
-/

namespace E6Adjoint.Combinatorics

set_option maxHeartbeats 800000

/-- Helper: `extProfile L = some [] ↔ ∀ w ∈ L, bbw w = .singular`. -/
theorem extProfile_eq_some_nil_iff (L : List Wt) :
    extProfile L = some [] ↔ ∀ w ∈ L, bbw w = .singular := by
  induction L with
  | nil => simp [extProfile]
  | cons a as ih =>
    constructor
    · intro h
      unfold extProfile at h
      rcases Option.map_eq_some_iff.mp h with ⟨ls, hmap, hflat⟩
      rw [List.mapM_cons] at hmap
      cases hca : cohomTerm (bbw a) with
      | none => rw [hca] at hmap; simp at hmap
      | some ha =>
        rw [hca] at hmap
        simp only [bind, Option.bind_some] at hmap
        cases hrest : as.mapM (fun ν => cohomTerm (bbw ν)) with
        | none => rw [hrest] at hmap; simp at hmap
        | some lrest =>
          rw [hrest] at hmap
          simp only [pure, Option.pure_def, Option.bind_some, Option.some.injEq] at hmap
          subst hmap
          simp only [List.flatten_cons, List.append_eq_nil_iff] at hflat
          intro w hw
          rcases List.mem_cons.mp hw with hw_eq | hwas
          · subst hw_eq
            rw [hflat.1] at hca
            cases hba : bbw w <;> rw [hba] at hca <;> simp [cohomTerm] at hca
          · exact ih.mp (by unfold extProfile; rw [hrest, Option.map_some, hflat.2]) w hwas
    · intro h
      have ha : bbw a = .singular := h a List.mem_cons_self
      have has : extProfile as = some [] := ih.mpr fun w hw => h w (List.mem_cons_of_mem a hw)
      unfold extProfile at has ⊢
      rcases Option.map_eq_some_iff.mp has with ⟨lrest, hrest, hflat⟩
      rw [List.mapM_cons, ha]
      change Option.map List.flatten (Option.bind (some []) fun x =>
        Option.bind (as.mapM fun ν => cohomTerm (bbw ν)) fun xs => some (x :: xs)) = some []
      rw [hrest]
      simp [hflat]

theorem extProfile_sublist_nil {L₁ L₂ : List Wt} (hsub : ∀ w ∈ L₁, w ∈ L₂)
    (h2 : extProfile L₂ = some []) : extProfile L₁ = some [] :=
  (extProfile_eq_some_nil_iff L₁).mpr fun w hw =>
    (extProfile_eq_some_nil_iff L₂).mp h2 w (hsub w hw)

theorem tensorMinuscule_twist_comm (v g : Wt) (d : ℤ) :
    tensorMinuscule v (dualL (twist d g)) = tensorMinuscule (twist (-d) v) (dualL g) := by
  have hdual : dualL (twist d g) = twist (-d) (dualL g) := by
    funext j; fin_cases j <;> simp [dualL, twist, mk] <;> ring
  rw [hdual]
  have horb : ∀ u : Wt, leviOrbit (twist (-d) u) = (leviOrbit u).map (twist (-d)) := by
    intro u
    have hrefl : ∀ i ∈ ([0, 2, 3, 4, 5] : List (Fin 6)), ∀ x : Wt,
        refl i (twist (-d) x) = twist (-d) (refl i x) := by
      intro i hi x
      fin_cases hi <;> (funext j; fin_cases j <;> simp [refl, twist, cartan] <;> try ring)
    have hstep : ∀ (n : ℕ) (S : List Wt),
        leviOrbitAux n (S.map (twist (-d))) = (leviOrbitAux n S).map (twist (-d)) := by
      intro n
      induction n with
      | zero => intro S; rfl
      | succ n ihn =>
        intro S
        simp only [leviOrbitAux]
        rw [← ihn]
        congr 1
        have hinj : Function.Injective (twist (-d)) := by
          intro x y hxy
          funext j
          have hj := congrFun hxy j
          by_cases hj1 : j = 1
          · subst hj1; simp [twist] at hj; omega
          · simpa [twist, hj1] using hj
        have hflat : (S.map (twist (-d))).flatMap (fun μ => [0, 2, 3, 4, 5].map fun i => refl i μ) =
            (S.flatMap fun μ => [0, 2, 3, 4, 5].map fun i => refl i μ).map (twist (-d)) := by
          rw [List.flatMap_map, List.map_flatMap]
          congr 1; funext x
          simp only [List.map_map, Function.comp_def]
          exact List.map_congr_left fun i hi => hrefl i hi x
        rw [hflat, ← List.map_append, List.dedup_map_of_injective hinj]
    exact hstep 16 [u]
  unfold tensorMinuscule
  rw [horb (dualL g)]
  generalize leviOrbit (dualL g) = orb
  rw [List.map_map]
  have hadd : ∀ w : Wt, v + twist (-d) w = twist (-d) v + w := by
    intro w; funext j; by_cases hj : j = 1 <;> simp [twist, hj] <;> ring
  congr 1
  exact List.map_congr_left fun w _ => hadd w

theorem dualL_twist (d : ℤ) (v : Wt) : dualL (twist d v) = twist (-d) (dualL v) := by
  funext j; fin_cases j <;> simp [dualL, twist, mk] <;> ring

-- Specific BBW facts for Lemmas 3.2 & 3.3 (compiled once, zero category overhead)
theorem bbw_O1_O0 : extIrr (.O, 1) (.O, 0) = some [] := by decide +kernel
theorem bbw_Sw4_O0 : extProfile (tensorMinuscule (dualL (mk 0 (0 - 1) 0 1 0 0)) (mk 0 0 0 0 0 0)) =
    some [(1, mk 0 0 0 0 0 0)] := by decide +kernel
theorem bbw_O0_S16 : extProfile (tensorMinuscule (mk 1 (-1) 0 0 0 1) (dualL (mk 0 0 0 0 0 0))) =
    some [] := by decide +kernel
theorem bbw_O1_S16 : extProfile (tensorMinuscule (mk 1 (-1) 0 0 0 1) (dualL (mk 0 1 0 0 0 0))) =
    some [] := by decide +kernel
theorem bbw_Sw4_S16 : extProfile (tensorMinuscule (mk 1 (-1) 0 0 0 1) (dualL (mk 0 (-1) 0 1 0 0))) =
    some [(1, mk 0 0 0 0 0 0)] := by decide +kernel

theorem bbw_fromGrT_mid : ∀ j : Fin 8,
    extProfile (fromGrT (mk 0 0 0 0 0 0) ((j.1 : ℤ) + 2)) = some [] ∧
    extProfile (fromGrT (mk 0 (-1) 0 1 0 0) ((j.1 : ℤ) + 2)) = some [] ∧
    extProfile (fromGrT (mk 0 1 0 0 0 0) ((j.1 : ℤ) + 2)) = some [] := by
  decide +kernel

theorem bbw_fromGrT_S1_extra :
    extProfile (fromGrT (mk 2 0 0 0 0 0) 11) = some [] ∧
    extProfile (fromGrT (mk 3 0 0 0 0 0) 11) = some [] ∧
    extProfile (fromGrT (mk 3 0 0 0 0 0) 12) = some [] := by
  decide +kernel

theorem bbw_fromGrT_S6 : ∀ (ia : Fin 3) (it : Fin 10),
    extProfile (fromGrT (mk 0 0 0 0 0 ((ia.1 : ℤ) + 1)) ((it.1 : ℤ) + 1)) = some [] := by
  decide +kernel

theorem bbw_toGrT_S6 : ∀ (ia : Fin 3) (it : Fin (ia.1 + 10)),
    extProfile (toGrT (mk 0 0 0 0 0 ((ia.1 : ℤ) + 1)) ((it.1 : ℤ) - (ia.1 : ℤ) + 1)) = some [] := by
  decide +kernel

theorem bbw_crit_S1_O : ∀ ia : Fin 3,
    extIrr (.S1 (ia.1 + 1), 1 - ((ia.1 + 1 : ℕ) : ℤ)) (.O, 0) = some [] := by decide +kernel

theorem bbw_crit_S6_O : ∀ ia : Fin 3,
    extIrr (.S6 (ia.1 + 1), 1 - ((ia.1 + 1 : ℕ) : ℤ)) (.O, 0) = some [] := by decide +kernel

theorem bbw_crit_S1_Sw4 : ∀ ia : Fin 3,
    extProfile (tensorMinuscule (dualL (mk ((ia.1 + 1 : ℕ) : ℤ) (1 - ((ia.1 + 1 : ℕ) : ℤ)) 0 0 0 0))
      (mk 0 (0 - 1) 0 1 0 0)) = some [(1, mk 0 0 0 0 0 ((ia.1 + 1 : ℕ) : ℤ))] := by
  decide +kernel

theorem bbw_crit_S1_O1 : ∀ ia : Fin 3,
    extProfile (tensorMinuscule (dualL (mk ((ia.1 + 1 : ℕ) : ℤ) (1 - ((ia.1 + 1 : ℕ) : ℤ)) 0 0 0 0))
      (mk 0 1 0 0 0 0)) = some [(0, mk 0 0 0 0 0 ((ia.1 + 1 : ℕ) : ℤ))] := by
  decide +kernel

theorem bbw_crit_S6_Sw4 : ∀ ia : Fin 3,
    extProfile (tensorMinuscule (dualL (mk 0 (1 - ((ia.1 + 1 : ℕ) : ℤ)) 0 0 0 ((ia.1 + 1 : ℕ) : ℤ)))
      (mk 0 (0 - 1) 0 1 0 0)) = some [(1, mk ((ia.1 + 1 : ℕ) : ℤ) 0 0 0 0 0)] := by
  decide +kernel

theorem bbw_crit_S6_O1 : ∀ ia : Fin 3,
    extProfile (tensorMinuscule (dualL (mk 0 (1 - ((ia.1 + 1 : ℕ) : ℤ)) 0 0 0 ((ia.1 + 1 : ℕ) : ℤ)))
      (mk 0 1 0 0 0 0)) = some [(0, mk ((ia.1 + 1 : ℕ) : ℤ) 0 0 0 0 0)] := by
  decide +kernel

theorem bbw_S3w6_H1 : extIrr (.S6 3, 0) (.S1 2, -1) = some [] := by decide +kernel
theorem bbw_S3w6_H2 : extIrr (.S6 3, 0) (.S1 1, 0) = some [] := by decide +kernel
theorem bbw_H1_S3w1 : extIrr (.S1 2, -1) (.S1 3, -2) = some [] := by decide +kernel
theorem bbw_H2_S3w1 : extIrr (.S1 1, 0) (.S1 3, -2) = some [] := by decide +kernel

/-- Decidable check for backward pairs involving `T̃_X` (`Lemmas 3.2 & 3.3`, including
`Lmin` pairs `d = 11` for `S^{2ω₁}, S^{3ω₁}` and `d = 12` for `S^{3ω₁}` via `bbw_fromGrT_S1_extra`). -/
def tTildePairOK (X_obj Y_obj : Obj) : Bool :=
  let d := X_obj.2 - Y_obj.2
  match X_obj.1, Y_obj.1 with
  | .T, .O => decide (0 ≤ d ∧ d ≤ 10)
  | .O, .T => decide (1 ≤ d ∧ d ≤ 10)
  | .T, .T => decide (1 ≤ d ∧ d ≤ 10)
  | .T, .S1 a => decide (1 ≤ a ∧ a ≤ 3 ∧ 1 ≤ d ∧ (d ≤ 10 ∨ (a = 2 ∧ d = 11) ∨ (a = 3 ∧ (d = 11 ∨ d = 12))))
  | .T, .S6 a => decide (1 ≤ a ∧ a ≤ 3 ∧ 1 ≤ d ∧ d ≤ 10)
  | .S1 a, .T => decide (1 ≤ a ∧ a ≤ 3 ∧ 1 - (a : ℤ) ≤ d ∧ d ≤ 10)
  | .S6 a, .T => decide (1 ≤ a ∧ a ≤ 3 ∧ 1 - (a : ℤ) ≤ d ∧ d ≤ 10)
  | _, _ => true

theorem backward_tTilde_pairs_ok :
    (∀ i j : Fin C1.length, i < j → tTildePairOK C1[j] C1[i] = true) ∧
    (∀ i j : Fin N66.length, i < j → tTildePairOK N66[j] N66[i] = true) ∧
    (∀ i j : Fin Lmin.flatten.length, i < j → tTildePairOK Lmin.flatten[j] Lmin.flatten[i] = true) := by
  decide +kernel

theorem targets_subset_certTable :
    ∀ w ∈ KO ++ KU ++ KT, w ∈ certTable.map CertRow.wt := by
  have h : (KO ++ KU ++ KT).all (fun x => decide (x ∈ certTable.map CertRow.wt)) = true := by
    decide +kernel
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp h w hw)

theorem C1_length_eq : C1.length = 72 := by decide
theorem N66_length_eq : N66.length = 66 := by decide
theorem Lmin_flatten_length_eq : Lmin.flatten.length = 72 := by decide

theorem C1_rot5_subset_U71 :
    let Lmin1 := twistBlock 1 Lmin.flatten
    let U71_list := Lmin1.take 5 ++ Lmin1.drop 6
    ∀ idx : Fin 72,
      (if h : idx.1 < 67 then C1[idx.1 + 5]'(by rw [C1_length_eq]; omega)
       else let o := C1[idx.1 - 67]'(by rw [C1_length_eq]; omega); (o.1, o.2 + 11)) ∈
        (Kind.S1 3, (2 : ℤ)) :: U71_list := by
  decide

theorem B0_length_eq : B0.length = 6 := by decide
theorem Aprime0_length_eq : Aprime0.length = 8 := by decide
theorem Bprime0_length_eq : Bprime0.length = 6 := by decide

theorem N66_getElem_eq : ∀ idx : Fin 66,
    N66[idx.1]'(by rw [N66_length_eq]; exact idx.2) =
      (B0[idx.1 % 6]'(by rw [B0_length_eq]; exact Nat.mod_lt _ (by omega)), ((idx.1 / 6 : ℕ) : ℤ)) := by
  decide

theorem C1_getElem_ge30_eq : ∀ idx : Fin 72, 30 ≤ idx.1 →
    C1[idx.1]'(by rw [C1_length_eq]; exact idx.2) =
      (B0[(idx.1 - 30) % 6]'(by rw [B0_length_eq]; exact Nat.mod_lt _ (by omega)),
       ((4 + (idx.1 - 30) / 6 : ℕ) : ℤ)) := by
  decide

theorem Lmin_flatten_getElem_lt24 : ∀ idx : Fin 72, idx.1 < 24 →
    Lmin.flatten[idx.1]'(by rw [Lmin_flatten_length_eq]; exact idx.2) =
      let o := Aprime0[idx.1 % 8]'(by rw [Aprime0_length_eq]; exact Nat.mod_lt _ (by omega))
      (o.1, o.2 + ((idx.1 / 8 : ℕ) : ℤ)) := by
  decide

theorem Lmin_flatten_getElem_ge24 : ∀ idx : Fin 72, 24 ≤ idx.1 →
    Lmin.flatten[idx.1]'(by rw [Lmin_flatten_length_eq]; exact idx.2) =
      let o := Bprime0[(idx.1 - 24) % 6]'(by rw [Bprime0_length_eq]; exact Nat.mod_lt _ (by omega))
      (o.1, o.2 + ((3 + (idx.1 - 24) / 6 : ℕ) : ℤ)) := by
  decide

end E6Adjoint.Combinatorics
