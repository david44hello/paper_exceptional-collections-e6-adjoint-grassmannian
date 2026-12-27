-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Combinatorics.Defs.Checks
public import E6Adjoint.Combinatorics.Defs.Collection
public import E6Adjoint.Combinatorics.Proofs.Section3Helpers
public import E6Adjoint.Combinatorics.Proofs.CayleyAndMonadEnd

@[expose] public section

/-! Pure combinatorial helpers for Sections 3 & 4 (zero category/scheme variables in scope):
- `extProfile_fromGrT_mem`, `bbw_fromGrT_S16_1`, `N66_irreducible_pairs_proof`,
- `supp86` properties, `Lmin_flatten_all_valid`, `monadEnd_indices_check`, `cayleyRowSpec_p16`,
- `Ttilde_in_C1_ge3`, `Lmin1_length_eq`, `U71_list_length_eq`, `U71_emb_eq`. -/

namespace E6Adjoint.Combinatorics

set_option maxHeartbeats 500000
set_option maxRecDepth 8000

theorem extProfile_fromGrT_mem {v : Wt} {d : ℤ} (h : extProfile (fromGrT v d) = some [])
    {g : Wt} (hg : g ∈ grT) :
    extProfile (tensorMinuscule (twist (-d) v) (dualL g)) = some [] := by
  have hmem : ∀ w ∈ tensorMinuscule (twist (-d) v) (dualL g), w ∈ fromGrT v d := by
    intro w hw
    unfold fromGrT
    exact List.mem_flatMap.mpr ⟨g, hg, hw⟩
  exact extProfile_sublist_nil hmem h

theorem bbw_fromGrT_S16_1 :
    extProfile (fromGrT (mk 1 (-1) 0 0 0 1) 1) = some [] := by
  decide +kernel

private def n66Window (x y : Kind) (d : ℤ) : Bool :=
  if x == Kind.T || y == Kind.T then true
  else if d == 0 then
    match x, y with
    | .S1 1, .O | .S6 1, .O | .S6 1, .S1 1
    | .S1 2, .O | .S1 2, .S1 1 | .S1 2, .S6 1
    | .S6 2, .O | .S6 2, .S1 1 | .S6 2, .S6 1 | .S6 2, .S1 2 => true
    | _, _ => false
  else decide (1 ≤ d ∧ d ≤ 10)

private def n66Twists : List ℤ := (List.range 11).map fun (n : ℕ) => (n : ℤ)

private theorem n66CheckedTable :
    B0.all (fun x => B0.all fun y => n66Twists.all fun d =>
      !n66Window x y d ||
        (extSummands (x, d) (y, 0)).all (fun s => decide (extProfile s = some []))) = true := by
  decide +kernel

private theorem n66Normalize (x y : Kind) (s t : ℤ) :
    extSummands (x, s) (y, t) = extSummands (x, s - t) (y, 0) := by
  have rev : 0 - (s - t) = t - s := by omega
  cases x <;> cases y <;> simp [extSummands, rev]

private def n66InRange (x y : Obj) : Bool :=
  B0.contains x.1 && B0.contains y.1 && n66Twists.contains (x.2 - y.2) &&
    n66Window x.1 y.1 (x.2 - y.2)

private theorem n66Pairwise : N66.Pairwise (fun y x => n66InRange x y = true) := by
  decide +kernel

theorem N66_irreducible_pairs_proof : irreducibleBackwardVanish N66 := by
  intro i j hij
  have h := n66Pairwise.rel_getElem_of_lt i.isLt j.isLt hij
  change (extSummands N66[j.1] N66[i.1]).all (fun s => decide (extProfile s = some [])) = true
  rcases hxj : N66[j.1] with ⟨kx, sx⟩
  rcases hyi : N66[i.1] with ⟨ky, sy⟩
  rw [hxj, hyi] at h
  simp only [n66InRange, Bool.and_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨hx, hy⟩, ht⟩, hw⟩ := h
  have hxy := List.all_eq_true.mp (List.all_eq_true.mp n66CheckedTable kx hx) ky hy
  have hc := List.all_eq_true.mp hxy _ ht
  rw [n66Normalize]
  simpa only [hw, Bool.not_true, Bool.false_or] using hc

-- Pure combinatorial helpers for Section 3 (`Lmin_and_mutated_exceptional`)
abbrev supp86 : Fin 11 → ℕ := ![8, 8, 8, 6, 6, 6, 6, 6, 6, 6, 6]

theorem supp86_eq_if (t : Fin 11) : supp86 t = if t.1 < 3 then 8 else 6 := by
  revert t; decide

theorem supp86_le_8 : ∀ t : Fin 11, supp86 t ≤ 8 := by decide

theorem supp86_anti : ∀ t₁ t₂ : Fin 11, t₁ ≤ t₂ → supp86 t₂ ≤ supp86 t₁ := by decide

abbrev fIdx68 : Fin 6 → Fin 8 := ![0, 1, 2, 3, 6, 7]
theorem fIdx68_mono : ∀ q₁ q₂ : Fin 6, q₁ < q₂ → fIdx68 q₁ < fIdx68 q₂ := by decide
theorem fIdx68_lt4 : ∀ q : Fin 6, q.1 < 4 → fIdx68 q < 4 := by decide
theorem fIdx68_lt5 : ∀ q : Fin 6, q.1 < 4 → fIdx68 q < 5 := by decide

/-- Flat 8-tuple lookup avoiding nested `Matrix.vecCons` / `Fin.cases` kernel blowup. -/
def vec8 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : α) : Fin 8 → α
  | ⟨0, _⟩ => x0
  | ⟨1, _⟩ => x1
  | ⟨2, _⟩ => x2
  | ⟨3, _⟩ => x3
  | ⟨4, _⟩ => x4
  | ⟨5, _⟩ => x5
  | ⟨6, _⟩ => x6
  | ⟨7, _⟩ => x7

theorem vecCons_eq_vec8 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : α) (i : Fin 8) :
    (![x0, x1, x2, x3, x4, x5, x6, x7] : Fin 8 → α) i = vec8 x0 x1 x2 x3 x4 x5 x6 x7 i := by
  rcases i with ⟨n, hn⟩
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n <;> first | rfl | omega

/-- Flat 6-tuple lookup avoiding nested `Matrix.vecCons` kernel blowup. -/
def vec6 {α : Type*} (x0 x1 x2 x3 x4 x5 : α) : Fin 6 → α
  | ⟨0, _⟩ => x0
  | ⟨1, _⟩ => x1
  | ⟨2, _⟩ => x2
  | ⟨3, _⟩ => x3
  | ⟨4, _⟩ => x4
  | ⟨5, _⟩ => x5

theorem vecCons_eq_vec6 {α : Type*} (x0 x1 x2 x3 x4 x5 : α) (i : Fin 6) :
    (![x0, x1, x2, x3, x4, x5] : Fin 6 → α) i = vec6 x0 x1 x2 x3 x4 x5 i := by
  rcases i with ⟨n, hn⟩
  rcases n with _ | _ | _ | _ | _ | _ | n <;> first | rfl | omega

/-- Fast predicate transfer: every `A_mut p` satisfies `P` if all `A'0 i` and `m7, m8` do. -/
theorem Amut_mem_A0_rel {α : Type*} (P : α → Prop)
    (x0 x1 x2 x3 x4 x5 x6 x7 m7 m8 : α)
    (hA0 : ∀ i : Fin 8, P ((![x0, x1, x2, x3, x4, x5, x6, x7] : Fin 8 → α) i))
    (hm7 : P m7) (hm8 : P m8) :
    ∀ p : Fin 8, P ((![x0, x1, x2, x3, x6, x7, m7, m8] : Fin 8 → α) p) := by
  intro p
  rw [vecCons_eq_vec8]
  have hA0v : ∀ i : Fin 8, P (vec8 x0 x1 x2 x3 x4 x5 x6 x7 i) := by
    intro i; rw [← vecCons_eq_vec8]; exact hA0 i
  rcases p with ⟨n, hn⟩
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n
  · exact hA0v 0
  · exact hA0v 1
  · exact hA0v 2
  · exact hA0v 3
  · exact hA0v 6
  · exact hA0v 7
  · exact hm7
  · exact hm8
  · omega

/-- Fast equality: for `p < 6`, `A_mut p = B'0 ⟨p, hp6⟩`. -/
theorem Amut_eq_B0_rel {α : Type*}
    (x0 x1 x2 x3 x6 x7 m7 m8 : α) (p : Fin 8) (hp6 : p.1 < 6) :
    (![x0, x1, x2, x3, x6, x7, m7, m8] : Fin 8 → α) p =
      (![x0, x1, x2, x3, x6, x7] : Fin 6 → α) ⟨p.1, hp6⟩ := by
  rw [vecCons_eq_vec8, vecCons_eq_vec6]
  rcases p with ⟨n, hn⟩
  dsimp only at hp6 ⊢
  rcases n with _ | _ | _ | _ | _ | _ | n <;> first | rfl | omega

/-- Fast predicate transfer: every `A'0 p` satisfies `P` if all `A_mut q` and `x4, x5` do. -/
theorem A0_mem_Amut_rel {α : Type*} (P : α → Prop)
    (x0 x1 x2 x3 x4 x5 x6 x7 m7 m8 : α)
    (hAm : ∀ q : Fin 8, P ((![x0, x1, x2, x3, x6, x7, m7, m8] : Fin 8 → α) q))
    (hx4 : P x4) (hx5 : P x5) :
    ∀ p : Fin 8, P ((![x0, x1, x2, x3, x4, x5, x6, x7] : Fin 8 → α) p) := by
  intro p
  rw [vecCons_eq_vec8]
  have hAmv : ∀ q : Fin 8, P (vec8 x0 x1 x2 x3 x6 x7 m7 m8 q) := by
    intro q; rw [← vecCons_eq_vec8]; exact hAm q
  rcases p with ⟨n, hn⟩
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n
  · exact hAmv 0
  · exact hAmv 1
  · exact hAmv 2
  · exact hAmv 3
  · exact hx4
  · exact hx5
  · exact hAmv 4
  · exact hAmv 5
  · omega

/-- Pure relation-level orthogonality transfer for the 8-object right-mutated block `A_mut`
(rewrites `![...]` to flat `vec8` → kernel-checks in < 2 seconds). -/
theorem Amut_orth0_rel {α : Type*} (R : α → α → Prop)
    (x0 x1 x2 x3 x4 x5 x6 x7 m7 m8 : α)
    (hA0 : ∀ i j : Fin 8, i < j →
      R ((![x0, x1, x2, x3, x4, x5, x6, x7] : Fin 8 → α) j)
        ((![x0, x1, x2, x3, x4, x5, x6, x7] : Fin 8 → α) i))
    (hM7_L : ∀ W, R x4 W → R m7 W)
    (hM7_R : ∀ W, R W x4 → R W m7)
    (hM7_H6 : R x4 x6) (hM7_H7 : R x4 x7)
    (hM8_H6 : R m8 x6) (hM8_H7 : R m8 x7)
    (hM8_to : ∀ W : α, R x5 W → R x6 W → R x7 W → R m8 W) :
    ∀ p₁ p₂ : Fin 8, p₁ < p₂ →
      R ((![x0, x1, x2, x3, x6, x7, m7, m8] : Fin 8 → α) p₂)
        ((![x0, x1, x2, x3, x6, x7, m7, m8] : Fin 8 → α) p₁) := by
  intro p₁ p₂ hp
  rw [vecCons_eq_vec8, vecCons_eq_vec8]
  have hA0v : ∀ i j : Fin 8, i < j →
      R (vec8 x0 x1 x2 x3 x4 x5 x6 x7 j) (vec8 x0 x1 x2 x3 x4 x5 x6 x7 i) := by
    intro i j hij; rw [← vecCons_eq_vec8, ← vecCons_eq_vec8]; exact hA0 i j hij
  rcases p₁ with ⟨n₁, h₁⟩
  rcases p₂ with ⟨n₂, h₂⟩
  change n₁ < n₂ at hp
  rcases n₂ with _ | _ | _ | _ | _ | _ | _ | _ | n₂
  · omega
  · rcases n₁ with _ | n₁; exact hA0v 0 1 (by decide); omega
  · rcases n₁ with _ | _ | n₁; exact hA0v 0 2 (by decide); exact hA0v 1 2 (by decide); omega
  · rcases n₁ with _ | _ | _ | n₁; exact hA0v 0 3 (by decide); exact hA0v 1 3 (by decide); exact hA0v 2 3 (by decide); omega
  · rcases n₁ with _ | _ | _ | _ | n₁; exact hA0v 0 6 (by decide); exact hA0v 1 6 (by decide); exact hA0v 2 6 (by decide); exact hA0v 3 6 (by decide); omega
  · rcases n₁ with _ | _ | _ | _ | _ | n₁; exact hA0v 0 7 (by decide); exact hA0v 1 7 (by decide); exact hA0v 2 7 (by decide); exact hA0v 3 7 (by decide); exact hA0v 6 7 (by decide); omega
  · rcases n₁ with _ | _ | _ | _ | _ | _ | n₁
    · exact hM7_L _ (hA0v 0 4 (by decide))
    · exact hM7_L _ (hA0v 1 4 (by decide))
    · exact hM7_L _ (hA0v 2 4 (by decide))
    · exact hM7_L _ (hA0v 3 4 (by decide))
    · exact hM7_L _ hM7_H6
    · exact hM7_L _ hM7_H7
    · omega
  · rcases n₁ with _ | _ | _ | _ | _ | _ | _ | n₁
    · exact hM8_to x0 (hA0v 0 5 (by decide)) (hA0v 0 6 (by decide)) (hA0v 0 7 (by decide))
    · exact hM8_to x1 (hA0v 1 5 (by decide)) (hA0v 1 6 (by decide)) (hA0v 1 7 (by decide))
    · exact hM8_to x2 (hA0v 2 5 (by decide)) (hA0v 2 6 (by decide)) (hA0v 2 7 (by decide))
    · exact hM8_to x3 (hA0v 3 5 (by decide)) (hA0v 3 6 (by decide)) (hA0v 3 7 (by decide))
    · exact hM8_H6
    · exact hM8_H7
    · exact hM7_R _ (hM8_to x4 (hA0v 4 5 (by decide)) (hA0v 4 6 (by decide)) (hA0v 4 7 (by decide)))
    · omega
  · omega

theorem Lmin_flatten_all_valid :
    Lmin.flatten.all (fun o => match o.1 with
      | .O | .T => true
      | .S1 a | .S6 a => decide (1 ≤ a ∧ a ≤ 3)) = true := by decide

-- Pure combinatorial helpers for Section 4 (`Section4_Fullness.lean`)
theorem monadEnd_indices_check : ∀ j : Fin certTable.length,
    (match certTable[j].rule with
     | .monadEnd kk nn tt =>
       decide ((j.1 = 318 ∧ kk = 3 ∧ nn = 6 ∧ tt = 6) ∨
               (j.1 = 341 ∧ kk = 4 ∧ nn = 1 ∧ tt = 8) ∨
               (j.1 = 342 ∧ kk = 4 ∧ nn = 6 ∧ tt = 8))
     | _ => true) = true := by decide

theorem cayleyRowSpec_p16 : ∀ j : Fin certTable.length,
    (match cayleyRowSpec j.1 with
     | none => true
     | some (p', _, _, _) => decide (p' = 1 ∨ p' = 6)) = true := by decide

theorem Ttilde_in_C1_ge3 : ∀ s : Fin 8, (Kind.T, ((s.1 + 3 : ℕ) : ℤ)) ∈ C1 := by decide

abbrev Lmin1List : List Obj := twistBlock 1 Lmin.flatten
abbrev U71List : List Obj := Lmin1List.take 5 ++ Lmin1List.drop 6

theorem Lmin1List_length_eq : Lmin1List.length = 72 := by decide
theorem U71List_length_eq : U71List.length = 71 := by decide

theorem Lmin1List_all_valid :
    Lmin1List.all (fun o => match o.1 with
      | .O | .T => true
      | .S1 a | .S6 a => decide (1 ≤ a ∧ a ≤ 3)) = true := by decide

theorem U71List_emb_eq : ∀ i : Fin 71,
    U71List[i.1]'(by rw [U71List_length_eq]; exact i.2) =
      Lmin1List[if i.1 < 5 then i.1 else i.1 + 1]'(by
        rw [Lmin1List_length_eq]; split_ifs <;> omega) := by decide

theorem monadEnd_count_one :
    (monadEndPieces 3 6 6).count (certTable[318]'(by decide)).wt = 1 ∧
    (monadEndPieces 4 1 8).count (certTable[341]'(by decide)).wt = 1 ∧
    (monadEndPieces 4 6 8).count (certTable[342]'(by decide)).wt = 1 := by
  decide +kernel

end E6Adjoint.Combinatorics
