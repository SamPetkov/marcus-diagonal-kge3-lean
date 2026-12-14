# Errata and deviations

This comparison uses the submitted manuscript of Samuil Petkov, *Strong Modulus Marcus Block-Permanent Inequality for All Block Counts with Diagonal Blocks of Size at Least Three, and an All-Rank Generalization of Chollet’s Conjecture*, Hexagon 2612.01991. Its `main.tex` has SHA-256 `759cfd00ad504db6136f8f71c9723b38c71614b11200788352f499208ddf66a7`. Locations refer to the numbered statements in the corresponding PDF. A demonstrated defect in a printed assertion would count as an erratum. A change in the scope or route of a proof counts as a deviation. Repeated uses of the same choice count once.

| Source | Errata | Deviations |
| --- | ---: | ---: |
| Hexagon 2612.01991 | 0 | 2 |

## Hexagon 2612.01991

### Errata

None identified in this comparison. The four main declarations in [the matrix proofs](../StrongModulusMarcus.lean) use the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`, with the additional hypotheses below passed as arguments.

### Deviations

1. **Theorems 1.1 and 1.3, proofs in Sections 4 and 5.** The manuscript invokes Lieb’s inequality and a Gaussian lower bound in both proofs. It also invokes Wick marginal and strict entropy estimates for Theorem 1.3. Lean states the first pair as [`LiebPermanentInequality` and `GaussianSubharmonicBound`](../StrongModulusMarcus.lean#L726-L743), and the second pair as [`ZhangWickMarginalBound` and `ZhangLemma15EntropyStrict`](../StrongModulusMarcus.lean#L1846-L1869). The corresponding arguments occur in `theoremB_strong_modulus_marcus`, `theoremB_equality_iff`, `theoremC_k2_nonneg_blockperm` and `theoremC_equality_iff`. The formalized results are implications conditional on these inputs.
2. **Proposition 4.2 and Theorem 1.1.** The paper proves the upper bound for the permanent by reducing to a matrix with one off-diagonal choice per row and then bounding the contribution of each directed cycle. The Lean proof retains [`AnariRezaeiEntropyBound`](../StrongModulusMarcus.lean#L750-L756) as an additional hypothesis of `theoremB_strong_modulus_marcus` and `theoremB_equality_iff`. It makes no positive semidefiniteness assumption on the modulus matrix. This hypothesis is absent from both declarations for Theorem 1.3.

## Proof route

The [convexity argument](../Pillar1_EntropyLogConvexity.lean), [contraction bounds](../Pillar2_ContractionPermanent.lean) and [scalar certificates](../BernsteinCertificates.lean) implement the analytic steps for the first theorem. [The matrix argument](../StrongModulusMarcus.lean) handles diagonal normalization, positivity, induction and the two equality criteria. The declarations use `B` for Theorem 1.1 and `C` for Theorem 1.3, following the manuscript’s section headings.

## Outside the scope of the proofs

The statements require each diagonal block to be diagonal. When the blocks have size two, their permanents must also be real and nonnegative. The proofs do not cover the unrestricted Marcus conjecture. The independent Python examples do not discharge any Lean hypothesis.

## References used for context

The manuscript’s references to Lieb, Anari–Rezaei and Zhang (arXiv:2612.07595v1) supply the context for the estimates. This record compares the Lean statements with Petkov’s submission only. It makes no independent finding about those external works.
