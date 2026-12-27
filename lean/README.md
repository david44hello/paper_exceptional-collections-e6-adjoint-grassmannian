<!-- LIVE-LINKS-START -->
**Partial formalization checked by Lean 4 (and Comparator with nanoda).**

Both compared theorems are conditional. The Lean proofs of Theorems 1.1 and 1.2 assume cited results and steps of this paper's own proof, including the geometric realization of the complexes and functors. Neither gives an unconditional proof for the adjoint variety. The geometric inputs are listed below.

| Check | What it tests | Result |
| --- | --- | --- |
| Lean 4 | Proof terms against their stated hypotheses | Passed |
| Comparator | Agreement with the two challenge statements | Passed |
| nanoda | Independent kernel check of the solution export | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_exceptional-collections-e6-adjoint-grassmannian/
<!-- LIVE-LINKS-END -->

# Kuznetsov and Smirnov's (2021) Conjecture Proven for the E6 Adjoint Variety

Theorem numbers as in version 2 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_exceptional-collections-e6-adjoint-grassmannian).

## What the formalization establishes

The paper studies exceptional collections of vector bundles on the adjoint variety X of type E₆. The two statements in [RegistryChallenge.lean](RegistryChallenge.lean) are implications. The library proves the conclusions from parameters describing the category, its objects and functors, together with explicit hypotheses. There are **two conditional statements, zero unconditional statements in the comparison and zero custom axiom declarations**.

| Paper | Conditional conclusion |
| --- | --- |
| Theorem 1.1 | A rectangular exceptional collection of 66 objects invariant under the diagram involution, a full exceptional collection of 72 pure bundles of ranks at most 56, and a minimal full Lefschetz decomposition among eleven-block competitors with the stated mutation and block sizes 8, 8, 8 followed by eight 6s. |
| Theorem 1.2 | Residual membership and orthogonality, polarization powers through 11, five natural isomorphisms of functors, and a full six-object collection. A strong tilting collection has the bipartite E₆ path algebra as its endomorphism algebra and yields the stated derived equivalence. |

Lean checks all 352 combinatorial rows of Appendix A. The passage from the rows to the category uses the hypotheses below. The critical-twist argument of Lemma 3.3 uses the adjoint monad and two minuscule tensor factors. The global surjectivity in Proposition 5.4 follows from the stated section and fiber identifications.

## What remains assumed

The [main statements](E6Adjoint/MainStatements.lean) take geometric data, coherence and a non-split extension, exact equivalences, the specified action of twists and pullback, and admissibility data as parameters. The second also takes a residual category with its structure, polarization, involution, and Serre functor data. [PrintedInputsThm11](E6Adjoint/Geometry/E6AdjointPinning.lean) supplies further assumptions for both theorems. [PrintedInputsThm12](E6Adjoint/Geometry/Section5Pinning.lean) includes those assumptions and adds the Section 5 inputs.

| Where | Assumptions requiring a geometric realization |
| --- | --- |
| Section 2.1 | The intended quotient, tangent and representation data, trivial weight-zero action, compatibility of twist and involution, exact inclusion in the derived category, and the contact short exact sequence. |
| Propositions 2.1 and 2.2 | Evaluation and dual evaluation data, two nonzero composites in a common one-dimensional subspace, the middle cohomology identification, graded layers, and bounded exterior complexes with prescribed terms and derived values. |
| Proposition 4.1 | The family of zero loci, nonempty open and closed orbit embeddings, identification of global sections, Koszul complexes, tensor products, projection formulas, restriction triangles and coverage of closed points. The section assignment and point-detecting objects are parameters. |
| Proposition 4.2 | Source and flag categories, exact functors, and the pullback filtrations with the stated Levi constituents. Individual relative Borel–Bott–Weil identifications enter as hypotheses. |
| Proposition 5.4, for Theorem 1.2 | The two irreducible target representations, equivariance, global generation and identification of the restriction maps with contraction, multiplication and the matrix action on cubics. |

Other inputs include Borel–Bott–Weil and Levi decomposition, Serre duality, admissibility, the Cayley-plane and F₄ collections, the skyscraper test, the A₂ classification, tilting and rigidity. The [proof guide](WHAT_TO_READ.md) explains the exact scope, sources and remaining identifications. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) names the two compared results. [SUPPORTING_RESULTS.tsv](SUPPORTING_RESULTS.tsv) lists 49 further declarations.

The package does not construct all these inputs simultaneously on X. Kernel and comparison checks do not certify such a realization. The comparison treats the diagram involution, without a separate conclusion about the full automorphism group or equivariance of every bundle. The functor identities are ordinary natural isomorphisms. The derived equivalence is an existence statement in the module convention described in the guide.

## How to verify

Install Lean and Lake with the version in [lean-toolchain](lean-toolchain), and install Python 3. In this folder run

```bash
bash scripts/check.sh
```

The expected final line is

```text
PASS Build, source scan and mapped declaration audit.
```

For the two statement comparisons, with the Comparator toolchain installed, run

```bash
lake comparator --config comparator.json
lake comparator --paranoid --config comparator.json
```

Copyright (C) Dave Goel 2026–now. All rights reserved for new material. Earlier Apache-2.0 material and third-party work retain their original terms. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
