# Lean proofs: weight computations and combinatorics for the full exceptional collection on the adjoint Grassmannian of type E6

The paper's link is on the front page of this repository.

This folder proves in Lean 4, with Lean's mathematical library, the root-system data, selected Borel–Weil–Bott weight computations and the combinatorial steps of the paper's proofs that the adjoint Grassmannian `X = E6/P2` carries a full exceptional collection of 72 equivariant vector bundles and that its residual category is equivalent to `D^b(E6)`. It proves the root data of `E6` used in the paper (36 positive roots, `dim X = 21`, the Fano index 11, the 72 roots behind `rk K_0(X) = 72`); the ranks and dimensions of the bundles and representations involved, by Weyl's dimension formula; the paper's duality formula; the outcome of the Borel–Weil–Bott computation on the weights printed in Lemma 3.1 and in the proofs of Lemmas 3.2, 3.3, 5.1 and Propositions 3.4, 4.1, 5.3, 5.4, including graded computations with the pieces of the extended tangent bundle; that every backward pair of irreducible bundles in the collection of Theorem 1.1(2) and in the Lefschetz decomposition of Theorem 1.1(3) has vanishing `Ext`; the object lists and block sizes of Theorem 1.1; the 153 target bundles of Proposition 4.1(3), the ranks and target marks of the table of Appendix A, and, for 305 of its 352 rows, that the printed deduction rule applies to the weights of earlier rows; and the deduction of the functor identities of Theorem 1.2(2) from two of its inputs. Every theorem uses only Lean's three standard axioms. Theorems 1.1 and 1.2 themselves are not formalized: Lean's library does not yet contain bounded derived categories of coherent sheaves on homogeneous varieties, their equivariant vector bundles, the Borel–Weil–Bott theorem, mutations of exceptional collections or Fourier–Mukai transforms.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 32 distinct declarations across 32 mapped rows (12 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
