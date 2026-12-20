# Marcus’s permanent inequality for matrices with diagonal blocks

[Hexagon 2612.01991v1](https://hexagonmath.org/2612.01991v1) · [Single-column PDF](reading-edition/main.pdf) · [LaTeX source](reading-edition/main.tex)

What happens to the permanent of a positive semidefinite matrix when each block is replaced by its own permanent? This Lean 4 companion studies the case in which every block on the main diagonal is itself diagonal. There is no bound on the number of blocks or the rank of the full matrix.

**The two main results are conditional in Lean.** The proofs take five distinct estimates as explicit hypotheses. The table below lists exactly which estimates each proof uses.

<!-- mathematical-illustration -->
## Can removing two minus signs create a negative eigenvalue?

Take two perpendicular unit vectors and a rotated copy of the pair. Record all their inner products in a matrix $G$. Its eigenvalues are nonnegative. At a $45^\circ$ rotation, changing its two negative entries to positive ones gives a matrix $C$ with smallest eigenvalue $1-\sqrt{2}$. Yet its **permanent**, the sum of products selecting one entry per row and column, rises from $3$ to $4$.

Replace each $G_{ab}$ with the block $\operatorname{diag}(G_{ab},1,1)$ to form $A$. Now $C$ records the absolute value of each block’s permanent. At $45^\circ$, the full permanent is $1{,}728$. Petkov’s preprint gives the bound $\operatorname{per}(C)\le\operatorname{per}(A)$ for complex Hermitian positive semidefinite $A$ with any number of blocks of size $k\ge3$, provided each block on the main diagonal is diagonal. Lean assumes three estimates and allows $C$ to have negative eigenvalues.

![One perpendicular pair rotates. Two corner entries change sign between G and its entrywise absolute value C, and the smallest eigenvalue of C dips below zero.](docs/intuition/motion.gif)

The rotation extends the paper’s $45^\circ$ example, with entries and statistics rounded for display.

[Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

## Results

Let $A$ be a complex Hermitian positive semidefinite matrix with $m \ge 1$ blocks in each row and column. Each block $A_{ab}$ has size $k \times k$, and every $A_{aa}$ is diagonal. Define $G_{ab} = \mathrm{per}(A_{ab})$ and $C_{ab} = |G_{ab}|$.

* [Theorem 1.1](StrongModulusMarcus.lean#L1424) for $k \ge 3$ gives
  $\mathrm{per}(A) \ge \mathrm{per}(C) \ge |\mathrm{per}(G)| = \mathrm{per}(G) \ge 0$.
  The argument allows arbitrary phases in $G$ and does not assume that $C$ is positive semidefinite.
* [Theorem 1.3](StrongModulusMarcus.lean#L2682) for $k = 2$ assumes that every entry of $G$ is real and nonnegative. It gives $\mathrm{per}(A) \ge \mathrm{per}(G) \ge 0$.

For both results, if each $A_{aa}$ is positive definite, then $\mathrm{per}(A) = \mathrm{per}(G)$ holds precisely when every off-diagonal block vanishes. See [the first equality criterion](StrongModulusMarcus.lean#L1455) and [the second](StrongModulusMarcus.lean#L2713).

## Which steps are formalized?

The [block definitions](Pillar2_ContractionPermanent.lean#L33-L58) distinguish two conditions. `HasDiagonalBlocks` requires the off-diagonal entries **within** every block $A_{aa}$ to vanish. `IsBlockDiagonal` says all blocks away from the diagonal vanish. The latter is the conclusion in the equality case.

For $k \ge 3$, [strict convexity in the logarithmic increment](Pillar1_EntropyLogConvexity.lean#L730) and a [row-norm bound for permanents of contractions](Pillar2_ContractionPermanent.lean#L1280) reduce the key comparison to a [strict scalar inequality](BernsteinCertificates.lean#L2740). These three files prove their results without any of the following five inputs. The fourth file combines them with estimates for the permanent. The $k = 2$ argument uses a separate [boundary estimate](StrongModulusMarcus.lean#L2353).

| Hypothesis in `StrongModulusMarcus.lean` | Used in | Estimate |
| --- | --- | --- |
| [`LiebPermanentInequality`](StrongModulusMarcus.lean#L726) | Both | Product bound for complementary principal submatrices |
| [`GaussianSubharmonicBound`](StrongModulusMarcus.lean#L739) | Both | Weighted lower bound for the log permanent |
| [`AnariRezaeiEntropyBound`](StrongModulusMarcus.lean#L750) | 1.1 | Upper bound for the log permanent of the balanced modulus matrix |
| [`ZhangWickMarginalBound`](StrongModulusMarcus.lean#L1846) | 1.3 | Two inequalities for permutation marginals |
| [`ZhangLemma15EntropyStrict`](StrongModulusMarcus.lean#L1860) | 1.3 | Strict entropy bound from non-strict marginal inequalities |

## Build and inspect

Install [elan](https://github.com/leanprover/elan) and Git. The project pins Lean 4.27.0 and [Mathlib v4.27.0](https://github.com/leanprover-community/mathlib4/tree/a3a10db0e9d66acbebf76c5e6a135066525ac900). The [Lake manifest](lake-manifest.json) records the transitive dependency revisions. Run these commands in the repository root.

~~~sh
lake exe cache get
lake build
lake env lean VerifyAxioms.lean
~~~

[VerifyAxioms.lean](VerifyAxioms.lean) prints the dependencies of all 54 theorem declarations and eight further lemmas. Every list should contain only `propext`, `Classical.choice` and `Quot.sound`. Axiom reports exclude assumptions passed as theorem arguments. Inspect the signatures above to see those arguments.

### Optional numerical and symbolic checks

The [Python companion](anc/verify_diagonal_marcus.py) checks symbolic identities and rational certificates. It also runs high-precision comparisons and floating-point matrix experiments. The examples illustrate the estimates and their boundary cases. They cannot establish the five inputs to the Lean proofs.

With Python 3.14 in a virtual environment, run

~~~sh
python -m pip install -r anc/requirements.txt
python anc/verify_diagonal_marcus.py
~~~

## Errata and deviations

The [comparison with Hexagon 2612.01991](docs/ERRATA-AND-DEVIATIONS.md) records **0 errata and 2 deviations**. Four imported mathematical estimates remain explicit hypotheses. A fifth hypothesis covers the upper bound proved by a functional digraph argument in Proposition 4.2 of the manuscript.

## Citation and rights

Samuil Petkov, Department of Physics, École normale supérieure, Université PSL, Paris. [*Strong Modulus Marcus Block-Permanent Inequality for All Block Counts with Diagonal Blocks of Size at Least Three, and an All-Rank Generalization of Chollet’s Conjecture*](https://hexagonmath.org/2612.01991), Hexagon 2612.01991. The submission describes the work as primarily AI-generated. Please cite the manuscript and the exact repository revision you use.

The submitted manuscript and its ancillary script carry [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The copy of the script here clarifies the numerical checks and stops if Python assertions are disabled. This repository specifies no separate license for the Lean sources. Lean, Mathlib and the Python dependencies retain their respective licenses.
