/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
import E6Adjoint.MainStatements
import E6Adjoint.Geometry.E6AdjointPinning
import E6Adjoint.Geometry.Section5Pinning

/-!
# Compared Statements for Version 1

Target statements of the two compared flagship theorems (`theorem_1_1` and `theorem_1_2`)
for *Kuznetsov and Smirnov's (2021) Conjecture Proved for the E6 Adjoint Variety* (version 1).

Both theorems take explicit typed hypothesis bundles (`PrintedInputsThm11`, `PrintedInputsThm12`)
encoding cited printed theorems together with the paper's geometric-pinning and sheaf-level
steps (Propositions 2.1–2.2 monad/exterior-power Postnikov filtrations, Lemma 3.3 critical-twist
Schur non-lifting, Proposition 4.1(1)–(2) F₄/P₁ restriction triangle and Koszul filtrations,
Proposition 4.2 relative-BBW Fourier–Mukai filtrations, and Proposition 5.4 Euler-operator
surjectivity) rather than deriving those sheaf-level steps from scheme cohomology.
-/

noncomputable section

set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Pretriangulated
open E6Adjoint.Triangulated E6Adjoint.TriangulatedCalculus E6Adjoint.Bundles
open E6Adjoint.GroupScheme E6Adjoint.Geometry E6Adjoint.MainStatements
open E6Adjoint.Combinatorics E6Adjoint.Pinning E6Adjoint.Section5Pinning

universe u

namespace E6Adjoint.Proofs.Section4

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
variable (D : E6AdjointObjects k)
variable [HasZeroObject (BoundedCoherentDerived D.X.X)]
  [HasShift (BoundedCoherentDerived D.X.X) ℤ]
  [Preadditive (BoundedCoherentDerived D.X.X)]
  [∀ n : ℤ, (shiftFunctor (BoundedCoherentDerived D.X.X) n).Additive]
  [Pretriangulated (BoundedCoherentDerived D.X.X)]
  [Linear k (BoundedCoherentDerived D.X.X)]
variable [PreservesFiniteLimits (Scheme.Modules.pullback D.sigmaIso.hom)]
variable (hCore : CoreBundleCoherence D)
variable (T sigmaStar : BoundedCoherentDerived D.X.X ≌ BoundedCoherentDerived D.X.X)
variable [T.functor.Additive] [T.functor.CommShift ℤ] [T.functor.IsTriangulated]
variable [T.inverse.Additive] [T.inverse.CommShift ℤ] [T.inverse.IsTriangulated]
variable [T.functor.Linear k] [T.inverse.Linear k]
variable [sigmaStar.functor.Additive] [sigmaStar.functor.CommShift ℤ] [sigmaStar.functor.IsTriangulated]
variable [sigmaStar.inverse.Additive] [sigmaStar.inverse.CommShift ℤ] [sigmaStar.inverse.IsTriangulated]

/-- **Theorem 1.1(1)–(3):** conditional on `PrintedInputsThm11` (cited external theorems plus
the geometric-pinning bridges of Sections 2.1–2.2, Lemma 3.3 critical twist, Proposition 4.1(1)–(2),
and Proposition 4.2 relative-BBW filtrations). -/
theorem theorem_1_1
    (hH : LeftAdmissibleData (triangulatedSpan (fun Y =>
      Y = T.inverse.obj (pureCohObj (D.S_bundle (2 • fundWeight 0) (isLP2Dominant_nsmul_omega1 2)) hCore.cohS2w1) ∨
      Y = pureCohObj (D.S_bundle (1 • fundWeight 0) (isLP2Dominant_nsmul_omega1 1)) hCore.cohSw1)))
    (P : PrintedInputsThm11 D hCore T sigmaStar) :
    Theorem_1_1_Statement D hCore T sigmaStar hH := by
  sorry

end E6Adjoint.Proofs.Section4

namespace E6Adjoint.Proofs.Section5

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
variable (D : E6AdjointObjects k)
variable [HasZeroObject (BoundedCoherentDerived D.X.X)]
  [HasShift (BoundedCoherentDerived D.X.X) ℤ]
  [Preadditive (BoundedCoherentDerived D.X.X)]
  [∀ n : ℤ, (shiftFunctor (BoundedCoherentDerived D.X.X) n).Additive]
  [Pretriangulated (BoundedCoherentDerived D.X.X)]
  [Linear k (BoundedCoherentDerived D.X.X)]
variable [PreservesFiniteLimits (Scheme.Modules.pullback D.sigmaIso.hom)]
variable (hCore : CoreBundleCoherence D)
variable (T sigmaStar : BoundedCoherentDerived D.X.X ≌ BoundedCoherentDerived D.X.X)
variable [T.functor.Additive] [T.functor.CommShift ℤ] [T.functor.IsTriangulated]
variable [T.inverse.Additive] [T.inverse.CommShift ℤ] [T.inverse.IsTriangulated]
variable [T.functor.Linear k] [T.inverse.Linear k]
variable [sigmaStar.functor.Additive] [sigmaStar.functor.CommShift ℤ] [sigmaStar.functor.IsTriangulated]
variable [sigmaStar.inverse.Additive] [sigmaStar.inverse.CommShift ℤ] [sigmaStar.inverse.IsTriangulated]

/-- **Theorem 1.2(1)–(3):** conditional on `PrintedInputsThm12` (Theorem 1.1 interface `P11`,
cited external theorems `[Ver96]`, `[Gab72]`, `[Bon89, Thm 6.2]`/`[Kel94]`, `[RZ03]`/`[Yek99]`,
and Proposition 5.4 geometric Schur-surjectivity interface `bbw_euler_composition_surj`). -/
theorem theorem_1_2
    (hN : RightAdmissibleData (rectLefschetzSpan D T (B0_res D hCore)))
    [HasZeroObject (R_res D hCore T).FullSubcategory]
    [HasShift (R_res D hCore T).FullSubcategory ℤ]
    [Preadditive (R_res D hCore T).FullSubcategory]
    [∀ n : ℤ, (shiftFunctor (R_res D hCore T).FullSubcategory n).Additive]
    [Pretriangulated (R_res D hCore T).FullSubcategory]
    [Linear k (R_res D hCore T).FullSubcategory]
    [∀ n : ℤ, (shiftFunctor (R_res D hCore T).FullSubcategory n).Linear k]
    [HasFiniteBiproducts (R_res D hCore T).FullSubcategory]
    [(R_res D hCore T).ι.Additive] [(R_res D hCore T).ι.CommShift ℤ]
    [(R_res D hCore T).ι.IsTriangulated] [(R_res D hCore T).ι.Linear k]
    (tauR sigmaR : (R_res D hCore T).FullSubcategory ≌ (R_res D hCore T).FullSubcategory)
    [tauR.functor.Additive] [tauR.functor.CommShift ℤ] [tauR.functor.IsTriangulated] [tauR.functor.Linear k]
    [tauR.inverse.Additive] [tauR.inverse.CommShift ℤ] [tauR.inverse.IsTriangulated] [tauR.inverse.Linear k]
    [sigmaR.functor.Additive] [sigmaR.functor.CommShift ℤ] [sigmaR.functor.IsTriangulated] [sigmaR.functor.Linear k]
    [sigmaR.inverse.Additive] [sigmaR.inverse.CommShift ℤ] [sigmaR.inverse.IsTriangulated] [sigmaR.inverse.Linear k]
    (serreR : SerreFunctorData k (R_res D hCore T).FullSubcategory)
    [serreR.equiv.functor.Additive] [serreR.equiv.functor.CommShift ℤ] [serreR.equiv.functor.IsTriangulated] [serreR.equiv.functor.Linear k]
    [serreR.equiv.inverse.Additive] [serreR.equiv.inverse.CommShift ℤ] [serreR.equiv.inverse.IsTriangulated] [serreR.equiv.inverse.Linear k]
    (hB0 : RightAdmissibleData (triangulatedSpan (fun Y => ∃ i : Fin 6, Y = B0_res D hCore i)))
    (P12 : PrintedInputsThm12 D hCore T sigmaStar (tauR := tauR) (sigmaR := sigmaR) (serreR := serreR)) :
    Theorem_1_2_Statement D hCore T sigmaStar (hN := hN) (tauR := tauR) (sigmaR := sigmaR) (serreR := serreR) (hB0 := hB0) := by
  sorry

end E6Adjoint.Proofs.Section5
