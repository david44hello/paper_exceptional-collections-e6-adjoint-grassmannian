# What is proved, and what is outside the formalization

The paper constructs a full exceptional collection of 72 `E6`-equivariant vector bundles on the adjoint Grassmannian `X = E6/P2` (Theorem 1.1) and proves that the residual category of its `Aut(X)`-invariant rectangular Lefschetz part is equivalent to `D^b(E6)` (Theorem 1.2). The proofs work in bounded derived categories of coherent sheaves on `X` and related homogeneous varieties and use the Borel–Weil–Bott theorem, monads, mutations, Serre functors and Fourier–Mukai transforms. Lean's mathematical library has abstract derived and triangulated categories, but not yet these categories of sheaves, their equivariant vector bundles, the Borel–Weil–Bott theorem or Fourier–Mukai transforms, so Theorems 1.1 and 1.2 are not formalized here. This folder proves the root-system data, the Borel–Weil–Bott weight computations, the rank counts and the combinatorial steps on which the proofs rest. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists the paper's results and the formalized steps, each with its Lean theorem or the reason it is not formalized.

## How the paper's objects are written in Lean

- **Weights** (`E6P2/Defs/Roots.lean`). A weight `a₁ω₁ + ⋯ + a₆ω₆` of `E6` (Bourbaki numbering) is the vector `Fin 6 → ℤ` of its coordinates, coordinate `i` holding `a_{i+1}`; `mk a₁ a₂ a₃ a₄ a₅ a₆` builds it. The coordinate `a₂` is the twist by `𝒪_X(1)`. `cartan` is the Cartan matrix, `refl i` the simple reflection `s_{i+1}`, `rho = ω₁ + ⋯ + ω₆`, `sigma` the diagram automorphism. The positive roots `posRoots` are the nonzero vectors of norm 2 with coefficients in `{0, 1, 2, 3}` in the basis of simple roots; `leviRoots` are those with zero `α₂`-coefficient (the Levi factor `A5` of `P2`). `dimE6 λ` and `rankL λ` are Weyl's dimension formula for `E6` and for the Levi factor: `dim V(λ)` and the rank of the irreducible bundle `𝒮^λ`.
- **The Borel–Weil–Bott computation** (`E6P2/Defs/BBW.lean`). `bbw ν` runs Bott's algorithm on `ν + ρ`: while a coordinate is negative, reflect at the first negative coordinate; a zero coordinate means `ν + ρ` is singular. The result is `singular` or `regular d w`, meaning cohomology `V(w)` in degree `d`, the number of reflections. `extProfile` lists the nonzero cohomology of a direct sum. `homSame` and `homOpp` are the decompositions of `(𝒮^{aω₁}(t))^∨ ⊗ 𝒮^{bω₁}` and `(𝒮^{aω₁}(t))^∨ ⊗ 𝒮^{bω₆}` printed in the proof of Lemma 3.1; `extIrr X Y` is `Ext^•(X, Y)` between irreducible objects computed from them (and their images under the diagram automorphism). The Borel–Weil–Bott theorem itself, which says that this computation gives the cohomology of the bundle, is not formalized.
- **Collections** (`E6P2/Defs/Collection.lean`). An object is a kind (`𝒪`, `T̃_X`, `𝒮^{aω₁}`, `𝒮^{aω₆}`) and a twist. `C1` is the ordering of Theorem 1.1(2) as printed, `Lmin` the blocks of Theorem 1.1(3), `LminSpec` their objects as described there.
- **Koszul targets** (`E6P2/Defs/Koszul.lean`). `KO`, `KU`, `KT` are the three families of Proposition 4.1(3). Tensor products with bundles whose Levi weight is minuscule are decomposed by the minuscule rule `tensorMinuscule`: the Levi-dominant weights `λ + w`, `w` running over the weights of the minuscule representation.
- **The table of Appendix A** (`E6P2/Defs/Certificate.lean`): its 352 rows as printed (round, weight, rank, target mark, rule as text).
- **The tables of Lemma 3.1 and Proposition 5.3** (`E6P2/Defs/Tables.lean`).
- **Graded computations and rule checks** (`E6P2/Defs/Checks.lean`). The extended tangent bundle `T̃_X` is not irreducible; `toGrT`, `fromGrT` and `grTgrT` compute `Ext` with its graded pieces `𝒪 ⊕ 𝒮^{ω₄}(-1) ⊕ 𝒪(1)`. These are graded computations: if the graded `Ext` vanishes, so does the `Ext` with `T̃_X`, by long exact sequences that are not formalized; where the graded `Ext` does not vanish (Lemma 3.3 at the critical twist), the paper's cancellation by a connecting map is not formalized. `checkRow` checks a row of the table of Appendix A against its printed rule and the weights of the earlier rows (seeds, the `T̃`- and `M₂`-rows, the filtrations of `V(ω₁) ⊗ 𝒮^μ`, `V(ω₆) ⊗ 𝒮^μ`, `V(ω₂) ⊗ 𝒮^μ`, and the monads `M₁, M₆` and `Λ²(M₁), Λ²(M₆)` tensored with `𝒮^μ`), decomposing every tensor product by the minuscule rule; symmetric squares are obtained as multiset differences.

## What is proved

Using only Lean's three standard axioms:

- **Root data (Sections 1, 2.1):** 36 positive roots, 15 for the Levi factor, `dim X = 21`; the highest root is `ω₂`; the 21 weights of the tangent space at the base point sum to `11ω₂` (Fano index 11); the 72 roots are distinct weights containing `ω₂` and permuted by the simple reflections (the 72 behind `rk K_0(X) = 72`).
- **Ranks and dimensions:** the ranks `6, 21, 56` of `𝒮^{kω₁}`, `𝒮^{kω₆}`, `15` of `𝒮^{ω₅}`, `𝒮^{ω₃}`, `20` of `𝒮^{ω₄}`, `35` of `𝒮^{ω₁+ω₆}`; the rank counts of Proposition 2.1 (`6 + 15 + 6 = 27 = dim V(ω₁)`, `1 + 20 + 36 + 20 + 1 = 78 = dim V(ω₂)`) and of Proposition 2.2 (`105`, `175 + 280`, `315 + 1050`, the binomial coefficients `C(15, k)`); the dimensions `27, 351, 3003, 650, 78`.
- **Duality (Section 2.1):** the paper's formula for `(𝒮^λ)^∨` equals `−w₀(λ)` for the longest element `w₀` of the Weyl group of the Levi factor, for every weight; and `𝒮^{ω₁} ⊗ 𝒮^{ω₆} = 𝒮^{ω₁+ω₆} ⊕ 𝒪_X(1)`.
- **Lemma 3.1, all parts, with the images under the diagram automorphism:** the Borel–Weil–Bott computation gives exactly the printed nonzero `Ext` groups (`Hom = V((b−a)ω₁)`, `Ext⁶` and `Ext¹⁵` for `a = b = 3`, `Ext⁴, Ext¹⁰, Ext¹¹, Ext¹⁷` for the opposite pair) and zero otherwise, for `0 ≤ t ≤ 10`, and the printed statements for the negative twists.
- **Borel–Weil–Bott inputs of Lemmas 3.2, 3.3, Proposition 3.4, Proposition 4.1, Lemma 5.1, Propositions 5.3, 5.4:** selected printed values, including the full 12-column table of Proposition 5.3 (the column `k = 11`, which the paper obtains from Serre duality, is computed directly).
- **Graded inputs with `T̃_X` (Lemmas 3.2, 3.3, 5.1):** `Ext` of the graded pieces of `T̃_X(t)` against `𝒪_X` (`1 ≤ t ≤ 9`), against itself (`2 ≤ t ≤ 9`), against `𝒮^{kω₁}`, `𝒮^{kω₆}` in both directions away from the critical twist, the two terms `V(kω₆)` in degrees 1 and 0 at the critical twist `t = 1 − k`, and against `E = 𝒮^{3ω₁}(-1)` and `F = 𝒮^{3ω₆}(-1)` (`0 ≤ t ≤ 10`).
- **Exceptionality, irreducible pairs (Proposition 3.4):** in the ordering of Theorem 1.1(2) and in the Lefschetz decomposition of Theorem 1.1(3), every backward pair of irreducible bundles has vanishing `Ext` by the Borel–Weil–Bott computation. Pairs involving `T̃_X` are not covered.
- **Theorem 1.1, the object lists:** the ordering of Theorem 1.1(2) consists of the 66 objects of the rectangular collection and the six bundles of rank 56; the blocks of Theorem 1.1(3) have sizes `(8, 8, 8, 6⁸)` and consist of the printed twist ranges; the starting block is invariant under the diagram automorphism.
- **Proposition 3.4:** the quadratic form `x₁² + x₁x₂ + x₂²` is positive definite.
- **Proposition 4.1(3):** the three families of target bundles have 51, 91 and 132 distinct weights, 153 in all.
- **Appendix A:** the table has 352 rows with distinct Levi-dominant weights; every printed rank is the rank of its weight; the rows marked as targets are exactly the 153 targets; Round 0 has 81 rows. For 305 rows (61 seeds, 10 `T̃`-rows, 10 `M₂`-rows, 96 filtration rows, 78 rows of the monads `M₁, M₆` and 50 rows of `Λ²(M₁), Λ²(M₆)`), the printed rule applies: the row's weight is produced from weights of earlier rows (once, where the rule needs multiplicity one). These are local checks; the 3 end-term rows and the 44 Cayley-plane rows are not checked.

Given two of the paper's statements about derived categories as explicit hypotheses:

- **Theorem 1.2(2), the deduction:** in any group in which a central element plays the shift, `𝕊 = τ^{−11}[21]` (Lemma 5.2), `τ⁶ = σ[11]` (Theorem 5.6) and `σ² = 1` give `τ = 𝕊[1]`, `τ¹² = [22]`, `𝕊⁶ = σ[5]`, `𝕊¹² = [10]`. The two inputs are not proved here.

## Where a Lean proof takes another route

- **Proposition 5.3, column `k = 11`.** The paper derives it from Serre duality; Lean runs the Borel–Weil–Bott computation on the printed decompositions at `k = 11`.

## What is outside the formalization

- Theorems 1.1 and 1.2 themselves, and the results of Kuznetsov–Smirnov, Belmans–Kuznetsov–Smirnov, Smirnov, Faenzi–Manivel and Bondal that they use.
- The Borel–Weil–Bott theorem, the tensor-product decompositions of the Levi factor's representations (the printed decompositions and the minuscule rule are used as given), Propositions 2.1, 2.2 as statements about bundles and complexes (the deduction rules of Appendix A rest on them), Lemmas 3.2, 3.3, Proposition 3.4, Propositions 4.1, 4.2, Theorem 4.3, Lemma 5.2, Proposition 5.4, Theorems 5.5, 5.6 as statements about derived categories, the passage from graded pieces to `T̃_X`, the rows of Appendix A whose rules are not checked, and Section 6.

## How this release was checked

- `bash scripts/check.sh` exits with the three lines shown in [README.md](README.md).
- For each of the 32 theorems, `#print axioms` reports only Lean's standard axioms (see [AUDIT.md](AUDIT.md); `PrintAxioms.lean` prints all 32).
