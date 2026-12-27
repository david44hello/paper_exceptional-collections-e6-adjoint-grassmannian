-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint.Combinatorics.Proofs.RuleOrbits

@[expose] public section

/-!
# Checking the elementary deduction rules in Appendix A

The check looks up prerequisites only in the earlier part of the ordered table.
Filtration rows count the output before testing the other summands, so that
repeated weights retain their multiplicity.
-/

namespace E6Adjoint.Combinatorics

set_option maxHeartbeats 450000
set_option maxRecDepth 16000

private theorem rows1to81 :
    checkResults.take 81 =
      List.replicate 81 (some true) := by
  unfold checkResults checkRow filtOK monadOK filt2OK monadL2OK grV2Pieces lam2M1Terms
    lam2M1Coh sym2W1 tensorList tensorMinuscule
  rw [RuleEval.orbit_eq]
  decide +kernel

private theorem rows82to137 :
    (checkResults.drop 81).take 56 =
      List.replicate 56 (some true) := by
  unfold checkResults checkRow filtOK monadOK filt2OK monadL2OK grV2Pieces lam2M1Terms
    lam2M1Coh sym2W1 tensorList tensorMinuscule
  rw [RuleEval.orbit_eq]
  decide +kernel

private theorem rows138to157 :
    (checkResults.drop 137).take 20 =
      List.replicate 20 (some true) := by
  unfold checkResults checkRow filtOK monadOK filt2OK monadL2OK grV2Pieces lam2M1Terms
    lam2M1Coh sym2W1 tensorList tensorMinuscule
  rw [RuleEval.orbit_eq]
  decide +kernel

private theorem rows158to192 :
    (checkResults.drop 157).take 35 =
      List.replicate 35 (some true) := by
  unfold checkResults checkRow filtOK monadOK filt2OK monadL2OK grV2Pieces lam2M1Terms
    lam2M1Coh sym2W1 tensorList tensorMinuscule
  rw [RuleEval.orbit_eq]
  decide +kernel

private theorem rows193to220 :
    (checkResults.drop 192).take 28 =
      List.replicate 28 (some true) := by
  unfold checkResults checkRow filtOK monadOK filt2OK monadL2OK grV2Pieces lam2M1Terms
    lam2M1Coh sym2W1 tensorList tensorMinuscule
  rw [RuleEval.orbit_eq]
  decide +kernel

private theorem rows221to235 :
    (checkResults.drop 220).take 15 =
      List.replicate 15 (some true) := by
  unfold checkResults checkRow filtOK monadOK filt2OK monadL2OK grV2Pieces lam2M1Terms
    lam2M1Coh sym2W1 tensorList tensorMinuscule
  rw [RuleEval.orbit_eq]
  decide +kernel

private theorem rows236to249 :
    (checkResults.drop 235).take 14 =
      List.replicate 14 (some true) := by
  unfold checkResults checkRow filtOK monadOK filt2OK monadL2OK grV2Pieces lam2M1Terms
    lam2M1Coh sym2W1 tensorList tensorMinuscule
  rw [RuleEval.orbit_eq]
  decide +kernel

private theorem rows250to261 :
    (checkResults.drop 249).take 12 =
      List.replicate 12 (some true) := by
  unfold checkResults checkRow filtOK monadOK filt2OK monadL2OK grV2Pieces lam2M1Terms
    lam2M1Coh sym2W1 tensorList tensorMinuscule
  rw [RuleEval.orbit_eq]
  decide +kernel

private theorem rows262to305 :
    (checkResults.drop 261).take 44 =
      List.replicate 14 none ++
      List.replicate 4 (some true) ++
      List.replicate 20 none ++
      List.replicate 6 (some true) := by
  unfold checkResults checkRow filtOK monadOK filt2OK monadL2OK grV2Pieces lam2M1Terms
    lam2M1Coh sym2W1 tensorList tensorMinuscule
  rw [RuleEval.orbit_eq]
  decide +kernel

private theorem rows306to319 :
    (checkResults.drop 305).take 14 =
      List.replicate 13 (some true) ++
      List.replicate 1 none := by
  unfold checkResults checkRow filtOK monadOK filt2OK monadL2OK grV2Pieces lam2M1Terms
    lam2M1Coh sym2W1 tensorList tensorMinuscule
  rw [RuleEval.orbit_eq]
  decide +kernel

private theorem rows320to332 :
    (checkResults.drop 319).take 13 =
      List.replicate 13 (some true) := by
  unfold checkResults checkRow filtOK monadOK filt2OK monadL2OK grV2Pieces lam2M1Terms
    lam2M1Coh sym2W1 tensorList tensorMinuscule
  rw [RuleEval.orbit_eq]
  decide +kernel

private theorem rows333to352 :
    (checkResults.drop 332) =
      List.replicate 7 none ++
      List.replicate 2 (some true) ++
      List.replicate 2 none ++
      List.replicate 6 (some true) ++
      List.replicate 3 none := by
  unfold checkResults checkRow filtOK monadOK filt2OK monadL2OK grV2Pieces lam2M1Terms
    lam2M1Coh sym2W1 tensorList tensorMinuscule
  rw [RuleEval.orbit_eq]
  decide +kernel

private theorem splitAfter (start len : ℕ) :
    checkResults.drop start =
      (checkResults.drop start).take len ++ checkResults.drop (start + len) := by
  rw [← List.drop_drop, List.take_append_drop]

theorem appA_rule_checks_proof :
    checkResults.count (some true) = 305 ∧ checkResults.count none = 47 ∧
    some false ∉ checkResults := by
  rw [← List.take_append_drop 81 checkResults, rows1to81,
      splitAfter 81 56, rows82to137,
      splitAfter 137 20, rows138to157,
      splitAfter 157 35, rows158to192,
      splitAfter 192 28, rows193to220,
      splitAfter 220 15, rows221to235,
      splitAfter 235 14, rows236to249,
      splitAfter 249 12, rows250to261,
      splitAfter 261 44, rows262to305,
      splitAfter 305 14, rows306to319,
      splitAfter 319 13, rows320to332,
      rows333to352]
  decide +kernel

end E6Adjoint.Combinatorics
