-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 1.00. Proposition 4.1(3) from one Koszul resolution and exact tensoring in each variable.
module

public import E6Adjoint.Derived.CayleyTransfer
public import E6Adjoint.Combinatorics.Defs.Koszul

@[expose] public section

/-!
# Tensoring the Koszul resolution on the F₄ slices

Write the product in the order Λʲ ⊗ E. Fixing E gives the exact functor on the
resolution. Fixing Λʲ gives the exact functor on the two contact triangles.
The two evaluations agree by definition because they use the same bifunctor.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Pretriangulated
open scoped ZeroObject
open E6Adjoint.TriangulatedCalculus E6Adjoint.Combinatorics

namespace E6Adjoint.KoszulTransfer

variable {D : Type*} [Category D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {Dom : Wt → Prop} {S : ∀ w, Dom w → D}
  {𝒯 : ObjectProperty D} [𝒯.IsTriangulated] [𝒯.IsClosedUnderIsomorphisms]

/-- The entry of the printed list for the j-th exterior power. -/
def lamWeight (j : Fin 7) : Wt := lamDual[j.val]'j.isLt

def exterior (S : ∀ w, Dom w → D) (hd : ∀ j, Dom (lamWeight j)) (j : Fin 7) : D :=
  S (lamWeight j) (hd j)

/-- The Koszul complex has Λʲ in degree -j. The subcomplex of terms in
degrees ≥ -5 has quotient Λ⁶[6] in the full complex, and so on.
`HasFiniteFiltration` records the outermost quotient first. -/
def Resolution (Λ : Fin 7 → D) (Z : D) : Prop :=
  HasFiniteFiltration Z ((List.finRange 7).reverse.map fun j => (Λ j)⟦(j.val : ℤ)⟧)

def Exact (F : D ⥤ D) : Prop :=
  ∃ (_ : F.Additive) (_ : F.CommShift ℤ), F.IsTriangulated

/-- Transport one Koszul tower. The shift of each term is the fixed degree
of that term, transported through the exact functor by its shift isomorphism. -/
theorem Resolution.mem {Λ : Fin 7 → D} {Z Y : D} (hZ : Resolution Λ Z)
    {F : D ⥤ D} (hF : Exact F) (proj : Nonempty (F.obj Z ≅ Y))
    (hTerm : ∀ j, 𝒯 (F.obj (Λ j))) : 𝒯 Y := by
  obtain ⟨_, _, _⟩ := hF
  obtain ⟨e⟩ := proj
  unfold Resolution at hZ
  refine mem_of_hasFiniteFiltration ((hZ.mapExact F).ofIso e) fun X hX => ?_
  obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hX
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hA
  exact 𝒯.prop_of_iso ((F.commShiftIso (j.val : ℤ)).app (Λ j)).symm
    (𝒯.le_shift _ _ (hTerm j))

/-! ## The irreducible tensor products -/

/-- A finite direct sum with a chosen order of the summands. -/
def directSum (xs : List D) : D := xs.foldr (fun X Y => Y ⊞ X) 0

theorem directSum_filtration (xs : List D) : HasFiniteFiltration (directSum xs) xs := by
  induction xs with
  | nil => exact .nil (isZero_zero D)
  | cons X xs ih =>
    exact .cons _ (binaryBiproductTriangle_distinguished (directSum xs) X) rfl rfl rfl ih

def Irred (S : ∀ w, Dom w → D) (X : D) (w : Wt) : Prop :=
  ∃ hw : Dom w, Nonempty (X ≅ S w hw)

/-- The single tensor product has exactly these irreducible summands. -/
def Split (S : ∀ w, Dom w → D) (X : D) (ws : List Wt) : Prop :=
  ∃ hd : ∀ w ∈ ws, Dom w,
    Nonempty (X ≅ directSum (ws.attach.map fun w => S w.val (hd w.val w.property)))

theorem Split.filtration {X : D} {ws : List Wt} (h : Split S X ws) :
    ∃ hd : ∀ w ∈ ws, Dom w,
      HasFiniteFiltration X (ws.attach.map fun w => S w.val (hd w.val w.property)) := by
  obtain ⟨hd, ⟨e⟩⟩ := h
  exact ⟨hd, (directSum_filtration _).ofIso e.symm⟩

def Targets (𝒯 : ObjectProperty D) (S : ∀ w, Dom w → D) : Prop :=
  ∀ w ∈ KO ++ KU ++ KT, ∃ hw : Dom w, 𝒯 (S w hw)

theorem Split.mem {X : D} {ws : List Wt} (h : Split S X ws) (ht : Targets 𝒯 S)
    (hsub : ∀ w ∈ ws, w ∈ KO ++ KU ++ KT) : 𝒯 X := by
  obtain ⟨_, hf⟩ := h.filtration
  refine mem_of_hasFiniteFiltration hf fun A hA => ?_
  obtain ⟨⟨w, hw⟩, _, rfl⟩ := List.mem_map.mp hA
  obtain ⟨_, hmem⟩ := ht w (hsub w hw)
  exact hmem

/-- Standard geometric laws for the tensor bifunctor. The minuscule rule
is needed only for the vector, the contact weight, and line bundles. -/
structure Products (S : ∀ w, Dom w → D) (hd : ∀ j, Dom (lamWeight j))
    (M : D ⥤ D ⥤ D) : Prop where
  exactFixLeft : ∀ j, j ≠ 0 → Exact (M.obj (exterior S hd j))
  unit : ∀ E, Nonempty ((M.obj (exterior S hd 0)).obj E ≅ E)
  line : ∀ j t (h : Dom (Combinatorics.mk 0 t 0 0 0 0)),
    Irred S ((M.obj (exterior S hd j)).obj (S _ h)) (twist t (lamWeight j))
  minuscule : ∀ j t g, (g = omega 0 ∨ j ≠ 0 ∧ g ∈ grT) → ∀ h : Dom (twist t g),
    Split S ((M.obj (exterior S hd j)).obj (S _ h)) (tensorMinuscule (lamWeight j) (twist t g))

variable {M : D ⥤ D ⥤ D} {hd : ∀ j, Dom (lamWeight j)}

theorem Products.split {j : Fin 7} {t : ℤ} {g : Wt} {X : D} (h : Products S hd M)
    (hg : g = omega 0 ∨ j ≠ 0 ∧ g ∈ grT) (hX : Irred S X (twist t g)) :
    Split S ((M.obj (exterior S hd j)).obj X) (tensorMinuscule (lamWeight j) (twist t g)) := by
  obtain ⟨hx, ⟨e⟩⟩ := hX
  obtain ⟨hs, ⟨f⟩⟩ := h.minuscule j t g hg hx
  exact ⟨hs, ⟨(M.obj (exterior S hd j)).mapIso e ≪≫ f⟩⟩

/-! ## Locating the summands in the three printed families -/

theorem twist_mem {t : ℕ} (h₃ : 3 ≤ t) (h₁₀ : t ≤ 10) : (t : ℤ) ∈ kTwists := by
  have h : ∀ i : Fin 8, (i.val : ℤ) + 3 ∈ kTwists := by decide
  have he : (t : ℤ) = ((t - 3 : ℕ) : ℤ) + 3 := by omega
  rw [he]
  exact h ⟨t - 3, by omega⟩

theorem lamWeight_mem (j : Fin 7) : lamWeight j ∈ lamDual :=
  List.getElem_mem (l := lamDual) j.isLt

theorem positive_mem {j : Fin 7} (hj : j ≠ 0) : lamWeight j ∈ lamDual.drop 1 := by
  cases j using Fin.cases with
  | zero => exact (hj rfl).elim
  | succ k => exact List.getElem_mem (l := lamDual.drop 1) k.isLt

variable {t : ℤ}

omit [𝒯.IsTriangulated] in
/-- All seven line-twisted terms are in the first family. -/
theorem Products.line_mem (h : Products S hd M) (ht : t ∈ kTwists) (hK : Targets 𝒯 S)
    {X : D} (hX : Irred S X (Combinatorics.mk 0 t 0 0 0 0)) (j : Fin 7) :
    𝒯 ((M.obj (exterior S hd j)).obj X) := by
  obtain ⟨hx, ⟨e⟩⟩ := hX
  obtain ⟨_, ⟨f⟩⟩ := h.line j t hx
  have hw : twist t (lamWeight j) ∈ KO :=
    List.mem_flatMap.mpr ⟨t, ht, List.mem_map_of_mem (lamWeight_mem j)⟩
  obtain ⟨_, hm⟩ := hK _ (List.mem_append_left _ (List.mem_append_left _ hw))
  exact 𝒯.prop_of_iso ((M.obj (exterior S hd j)).mapIso e ≪≫ f).symm hm

/-- All summands of the seven vector products are in the second family. -/
theorem Products.vector_mem (h : Products S hd M) (ht : t ∈ kTwists) (hK : Targets 𝒯 S)
    {X : D} (hX : Irred S X (Combinatorics.mk 1 t 0 0 0 0)) (j : Fin 7) :
    𝒯 ((M.obj (exterior S hd j)).obj X) := by
  have he : twist t (omega 0) = Combinatorics.mk 1 t 0 0 0 0 := by
    funext i
    fin_cases i <;> simp [twist, omega, Combinatorics.mk]
  rw [← he] at hX
  refine (h.split (j := j) (Or.inl rfl) hX).mem hK fun w hw => ?_
  have hU : w ∈ KU := List.mem_flatMap.mpr ⟨t, ht,
    List.mem_flatMap.mpr ⟨lamWeight j, lamWeight_mem j, hw⟩⟩
  exact List.mem_append_left _ (List.mem_append_right _ hU)

/-- Each of the three irreducible contact pieces contributes via the third
family, which begins at j = 1. -/
theorem Products.piece_mem (h : Products S hd M) (ht : t ∈ kTwists) (hK : Targets 𝒯 S)
    {j : Fin 7} (hj : j ≠ 0) {X : D} {g : Wt} (hg : g ∈ grT)
    (hX : Irred S X (twist t g)) : 𝒯 ((M.obj (exterior S hd j)).obj X) := by
  refine (h.split (j := j) (Or.inr ⟨hj, hg⟩) hX).mem hK fun w hw => ?_
  have hT : w ∈ KT := List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr
    ⟨lamWeight j, positive_mem hj, List.mem_flatMap.mpr ⟨g, hg, hw⟩⟩⟩
  exact List.mem_append_right _ hT

/-! ## Tensoring the two contact triangles -/

/-- Exactly the object and triangle data needed from `contact_triangles t`.
Here `E` is T̃(t), and `TX` is the ordinary tangent bundle with the same twist. -/
def Contact (S : ∀ w, Dom w → D) (O : ℤ → D) (E : D) (t : ℤ) : Prop :=
  ∃ (TX : D) (ext tan : Triangle D),
    ext ∈ distTriang D ∧ ext.obj₁ = O t ∧ ext.obj₂ = E ∧ ext.obj₃ = TX ∧
    tan ∈ distTriang D ∧ Irred S tan.obj₁ (Combinatorics.mk 0 (t - 1) 0 1 0 0) ∧
    tan.obj₂ = TX ∧ tan.obj₃ = O (t + 1)

variable {O : ℤ → D}

/-- Apply an exact functor to both triangles, assembling the ordinary tangent
bundle first and then the extension. No splitting of either triangle is used. -/
theorem Contact.mem {E : D} {F : D ⥤ D} (h : Contact S O E t) (hf : Exact F)
    (hO : ∀ r, Irred S (O r) (Combinatorics.mk 0 r 0 0 0 0))
    (hPieces : ∀ g ∈ grT, ∀ X, Irred S X (twist t g) → 𝒯 (F.obj X)) :
    𝒯 (F.obj E) := by
  obtain ⟨_, _, _⟩ := hf
  obtain ⟨TX, ext, tan, he, he₁, he₂, he₃, ht, ht₁, ht₂, ht₃⟩ := h
  have hTX : 𝒯 (F.obj TX) := by
    rw [← ht₂]
    refine prop_of_distTriang (F.mapTriangle.obj tan) (F.map_distinguished tan ht) ?_ ?_
    · refine hPieces (Combinatorics.mk 0 (-1) 0 1 0 0) (by simp [grT]) tan.obj₁ ?_
      have hw : twist t (Combinatorics.mk 0 (-1) 0 1 0 0) = Combinatorics.mk 0 (t - 1) 0 1 0 0 := by
        funext i
        fin_cases i <;> simp [twist, Combinatorics.mk]
        omega
      rwa [hw]
    · refine hPieces (Combinatorics.mk 0 1 0 0 0 0) (by simp [grT]) tan.obj₃ ?_
      have hw : twist t (Combinatorics.mk 0 1 0 0 0 0) = Combinatorics.mk 0 (t + 1) 0 0 0 0 := by
        funext i
        fin_cases i <;> simp [twist, Combinatorics.mk]
        omega
      rw [hw, ht₃]
      exact hO _
  rw [← he₂]
  refine prop_of_distTriang (F.mapTriangle.obj ext) (F.map_distinguished ext he) ?_ ?_
  · refine hPieces (Combinatorics.mk 0 0 0 0 0 0) (by simp [grT]) ext.obj₁ ?_
    have hw : twist t (Combinatorics.mk 0 0 0 0 0 0) = Combinatorics.mk 0 t 0 0 0 0 := by
      funext i
      fin_cases i <;> simp [twist, Combinatorics.mk]
    rw [hw, he₁]
    exact hO _
  · change 𝒯 (F.obj ext.obj₃)
    rwa [he₃]

/-- The degree-zero term is the given generator. The positive terms follow
from the actual contact triangles after applying Λʲ ⊗ -. -/
theorem Products.tilde_mem (h : Products S hd M) (ht : t ∈ kTwists) (hK : Targets 𝒯 S)
    (hO : ∀ r, Irred S (O r) (Combinatorics.mk 0 r 0 0 0 0))
    {E : D} (hc : Contact S O E t) (hE : 𝒯 E) (j : Fin 7) :
    𝒯 ((M.obj (exterior S hd j)).obj E) := by
  by_cases hj : j = 0
  · subst j
    obtain ⟨e⟩ := h.unit E
    exact 𝒯.prop_of_iso e.symm hE
  · exact hc.mem (h.exactFixLeft j hj) hO fun _ hg _ hX => h.piece_mem ht hK hj hg hX

/-! ## A common resolution and the projection formula -/

variable {ι : Type*} {V E : ℤ → D} {OY UY Res : ι → ℕ → D}

/-- The target-valued families OY, UY and Res are pushed forward from the slice.
The object OY s 0 is the untwisted pushforward. Each slice has just one tower,
independent of t. The tensor bifunctor and its laws are common to all slices. -/
def Inputs (R : (Fin 7 → D) → D → Prop) (S : ∀ w, Dom w → D) (O V E : ℤ → D) (OY UY Res : ι → ℕ → D) : Prop :=
  ∃ (M : D ⥤ D ⥤ D) (hd : ∀ j, Dom (lamWeight j)),
    Products S hd M ∧
    (∀ t : ℕ, 3 ≤ t → t ≤ 10 →
      Exact (M.flip.obj (O t)) ∧ Exact (M.flip.obj (V t)) ∧ Exact (M.flip.obj (E t))) ∧
    (∀ s, R (exterior S hd) (OY s 0)) ∧
    ∀ s (t : ℕ), 3 ≤ t → t ≤ 10 →
      Nonempty ((M.obj (OY s 0)).obj (O t) ≅ OY s t) ∧
      Nonempty ((M.obj (OY s 0)).obj (V t) ≅ UY s t) ∧
      Nonempty ((M.obj (OY s 0)).obj (E t) ≅ Res s t)

/-- Proposition 4.1(3), the three resolutions in the proof. Use each of
the three projection formulas with the *same* hZ. All target-list inclusions
and all shifts are derived. The input `hE` is the existing T̃(t) generator. -/
theorem Inputs.mem (h : Inputs Resolution S O V E OY UY Res) (s : ι)
    (t : ℕ) (h₃ : 3 ≤ t) (h₁₀ : t ≤ 10)
    (hO : ∀ r, Irred S (O r) (Combinatorics.mk 0 r 0 0 0 0))
    (hV : Irred S (V t) (Combinatorics.mk 1 t 0 0 0 0))
    (hc : Contact S O (E t) t) (hK : Targets 𝒯 S) (hE : 𝒯 (E t)) :
    𝒯 (OY s t) ∧ 𝒯 (UY s t) ∧ 𝒯 (Res s t) := by
  obtain ⟨M, hd, hp, hExact, hRes, hProj⟩ := h
  have hZ := hRes s
  obtain ⟨fO, fU, fT⟩ := hExact t h₃ h₁₀
  obtain ⟨eO, eU, eT⟩ := hProj s t h₃ h₁₀
  have ht := twist_mem h₃ h₁₀
  exact ⟨hZ.mem fO eO (hp.line_mem ht hK (hO t)),
    hZ.mem fU eU (hp.vector_mem ht hK hV),
    hZ.mem fT eT (hp.tilde_mem ht hK hO hc hE)⟩

/-- Push forward the restriction triangle T̃_Y(t) → T̃_X(t)|_Y → U_Y(t).
The last two memberships of `Inputs.mem` give the missing generator. -/
theorem mem_of_restriction {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] {A B U : C}
    (h : ∃ R : Triangle C, R ∈ distTriang C ∧ R.obj₁ = A ∧ R.obj₂ = B ∧ R.obj₃ = U)
    (hB : 𝒯 (F.obj B)) (hU : 𝒯 (F.obj U)) : 𝒯 (F.obj A) := by
  obtain ⟨R, hR, rfl, rfl, rfl⟩ := h
  exact prop_of_distTriang (F.mapTriangle.obj R).invRotate
    (inv_rot_of_distTriang _ (F.map_distinguished R hR)) (𝒯.le_shift (-1) _ hU) hB

end E6Adjoint.KoszulTransfer
