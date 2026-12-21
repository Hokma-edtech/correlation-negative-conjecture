# Edge correlations in weighted random forests

[ForestCorrelations.pdf](ForestCorrelations.pdf) · [LaTeX source](ForestCorrelations.tex) · [Lean audit](checks/LeanLog.txt) · [Integer certificate](checks/CertificateLog.txt)

For a finite multigraph, choose an unrooted spanning forest with probability proportional to the product of its edge weights. The empty forest has weight one. The weighted Kahn–Grimmett–Winkler conjecture asks whether the indicators of any two distinct edges have nonpositive covariance.

**Status. The general factor 1 remains open in this work.** The English manuscript gives a computer-assisted bound for every graph and proves the exact sign in several classes. The Lean files distinguish theorems about enumerated graphs from theorems about their partition tables.

## Results

| Manuscript | Result | Verification |
| --- | --- | --- |
| Theorem 1.1 | For all nonnegative weights, the joint inclusion probability is at most **81/80** times the product of the marginal probabilities. | Matrix stability results from the literature and [32,661 exact sign checks](ForestCertificate.py) on full parameter regions. |
| Theorem 4.1 | A positive abstract table on 15 partitions is matrix stable and has limiting ratio **197438745/195244729 > 90/89**. No graph realizes it. | [Symbolic expansion](MatrixBarrier.py), [Lean squares](MatrixBarrier.lean) and an analytic proof on paper. This is a limitation of a proof method. |
| Theorem 5.1 | The normalized Rayleigh difference is at least the square of the determinant of the cross-pair matrix for the specified assemblies. | [Assembly.lean](Assembly.lean) and [ExactTerminal.lean](ExactTerminal.lean) prove the rational assembly result. Graph reductions use the cited references. |
| Theorem 6.2 | Proportional attachments on each side reduce to a sum of differences on smaller merged graphs. This excludes such pieces in a minimal counterexample if all other pieces have at most three contacts. | [Profile.lean](Profile.lean) checks the algebra under the stated local identities. [ProfileCheck.py](ProfileCheck.py) checks 24 examples. |
| Theorems 7.2 and 7.3 | Delete the two marks, then remove an endpoint of one mark. The exact sign holds if every remaining block is a bridge, triangle or isolated vertex. | The derivative identities are proved on paper. [TreePinning.lean](TreePinning.lean) checks the scalar tree recursion, [VertexSum.lean](VertexSum.lean) the scalar gluing inequalities, and [TriangleCheck.py](TriangleCheck.py) the polynomial signs. |
| Theorems 7.4 and 7.5 | Delete the endpoints of one marked edge and the other marked edge. The exact sign holds if the resulting simple graph is a cactus. The forest case gives a stronger inequality for all directions. | [Energy](Energy.lean), [Schur lift](SchurLift.lean), [phases](Phase.lean) and [orthogonal correction](CactusEnergy.lean). The graph-to-matrix argument is on paper. |
| Proposition 7.6 | A single choice of unit complex phases can meet the cycle prescription exactly on cactus graphs. Three internally disjoint paths give a rank obstruction. | [Phase.lean](Phase.lean) verifies the Gram determinant argument. |
| Theorem 7.8 and Proposition 7.9 | A second test uses only the median block of three vertices after removing one marked endpoint. Arbitrary untested two-terminal pieces there can be compressed. | [Incident.lean](Incident.lean) and [TwoAttachment.lean](TwoAttachment.lean) check the three-terminal algebra. |
| Proposition 8.3 | Failure would force a smaller pair of graph tables with four strict side inequalities. | [Minors.lean](Minors.lean) proves the obstruction using enumerated graphs. |
| Theorem 8.4 and Corollary 8.5 | A simultaneous covariance bound constrains a smallest failing graph. With at least 98 background edges its limiting ratio would be below 26244/25921. | [Stationary.lean](Stationary.lean) verifies the numerical bound conditional on the local and aggregate estimates. This restriction only concerns minimal failures. |
| Theorem 8.6 and Corollary 8.7 | In a smallest failing graph, the maximum excess $nu/(AB)-1$ is at most $1/(2m)+O(m^{-3/2})$ and is strictly below $1/80$ for $m\ge58$ background edges. Excess at least $1/80$ would force background degree at most 17. | [Corner.lean](Corner.lean) checks the scalar bounds given the moment, Hessian and real-rootedness estimates. |
| Theorem 9.1 and Corollary 9.2 | The conjecture is equivalent to monotonicity of terminal energy and to a positive semidefinite signed Laplacian. | [TerminalEnergy.lean](TerminalEnergy.lean) checks the algebra, [PathExample.lean](PathExample.lean) checks why entrywise and coefficientwise tests fail. |
| Theorem 9.4 | Only the block containing the retained edge needs to satisfy the cactus test after deleting that edge. | The argument in Section 9 combines the terminal equivalence with the derivative of a vertex sum. |
| Theorem 9.5 and Corollary 9.6 | When both endpoints of the mark are on a single path, a common attachment ratio on the other paths suffices in the setting of Corollary 9.6. | [RatioCompression.lean](RatioCompression.lean) checks the energy identity and its sign under the stated hypotheses. |
| Theorem 10.1 and Corollary 10.2 | The exact sign holds when the remaining block consists of the mark and internally disjoint paths between its endpoints. The paper characterizes strictness for a bundle with no other blocks. | [BundleSign.lean](BundleSign.lean) derives the graph inequality from projected data and a matching identity. The general construction of the data is on paper. |
| Proposition 10.3 | Three two-edge paths of unit edge weight, six independent attachment weights and two variable marked weights. | [ThreePaths.lean](ThreePaths.lean) proves the sign directly from the edge list for all eight nonnegative integer parameters. |
| Section 10.6 | The path identity fails as a lower bound on a five-edge piece. Its exact remainder in one direction is $-16/14415$. | [Obstacle.lean](Obstacle.lean) and [ObstacleCheck.py](ObstacleCheck.py) compute this obstruction independently. |

## Applying the local test

Let the two marks be disjoint edges $e$ and $f=ab$. For Theorem 9.4, delete $a,b$ and all their incident edges, keeping $e$. Find the block $X$ containing $e$, with a bridge counted as a block. Remove $e$ from $X$, discard loops and merge parallel edges. If every remaining edge belongs to at most one simple cycle, the exact sign holds at all nonnegative weights. Every other block can be arbitrary. Either mark may be used first.

For example, take a chain of cycles meeting at cut vertices, join its ends by $e$, and connect $a,b$ to the chain in any way. The test allows any number of cycles, of any lengths.

**The parallel-path test** uses the same block. If $e=LR$ and $X-e$ is a union of internally vertex-disjoint paths joining $L$ to $R$, Theorem 10.1 applies with arbitrary nonnegative weights. It allows a theta graph with three such paths, or any larger number, without a common attachment ratio. For a graph consisting only of the paths, $e$, the two terminals and their incident edges, assume the path and marked activities are positive. The inequality is strict precisely when some positive edges $ai,bj$ have $i\ne j$.

For instance, join $L,R,a,b$ to each of three vertices and add $LR,ab$. In either deletion order the remaining interior is a theta graph. When the six edges from $L,R$ have weight one, Proposition 10.3 gives a three-square decomposition with a 66-term nonnegative remainder.

Theorem 10.1 does not settle a general theta interior where the endpoints of the retained edge lie strictly inside different paths. The negative remainder in Section 10.6 concerns only a proposed extension of the path identity. It gives no counterexample to the forest inequality.

## Equivalent open inequalities

Take a background graph and two marked edges. Write the forest polynomial after their insertion as

$$
n + Ax + By + uxy.
$$

The exact sign is equivalent to $AB-nu\ge 0$ for positive marked weights. Let $X_0$ be the **unnormalized** table before identifying two more vertices and $X_1$ the corresponding table after identifying them. Both use the same edge weights. Adding an edge of weight $t$ between those vertices gives the difference $a+bt+ct^2$, where

$$
a=A_0B_0-n_0u_0,\qquad c=A_1B_1-n_1u_1,\qquad
b=A_0B_1+A_1B_0-n_0u_1-n_1u_0.
$$

**Problem 8.1** asks for the following implication for every such pair of integer-weight graph tables.

$$
a\ge0,\quad c\ge0,\quad b<0\quad\Longrightarrow\quad b^2\le 4ac.
$$

- [Mixture.lean](Mixture.lean) proves the equivalence in the homogeneous edge model. [IntegerCriterion.lean](IntegerCriterion.lean) proves that any failing integer-weight graph yields a strict violation on a smaller instance. The manuscript explains how to pass from integer weights to real weights.
- [CrossSquare.lean](CrossSquare.lean) computes a graph family with $b=2-2k^2$ and $b^2<4ac$ for every integer $k\ge2$. A coefficientwise proof would fail already on this family.
- The abstract vectors $(28,12,12,5)$ and $(15,4,4,1)$ pass the six endpoint inequalities and give a negative value at $t=1$. The proof must use more information about the common graph. These vectors carry no claim of graph realizability.
- [Pinned.lean](Pinned.lean) supplies a second route via a two-by-two derivative matrix. Its general sufficient condition remains unproved.

There is also a single-direction formulation. For $f=ab$ and $e=ij$, at zero marked activities let $v_i,v_j$ denote the probabilities of connection to $a$. Put $q=v_j e_i-v_i e_j$. Equation (16) identifies $q^{\mathsf T}D_b q$ with $2v_i v_j$ times the derivative of the connection probability between $i$ and $j$ in the activity of $f$. For positive connection masses, this is an **equivalence**. Positive approximations handle vanishing masses in the universal question.

## What Lean verifies

The conclusion of `ExactTerminal.negative` holds for **any finite list** of admissible rational pieces and any two nonnegative rational marked weights. The constructors in [Stars.lean](Stars.lean) encode single stars, aligned double stars, and three-contact tables satisfying the two inequalities in equation (11) of the manuscript. The latter inequalities are hypotheses on the local data. The star tables come from direct enumeration in [StarsEnumeration.lean](StarsEnumeration.lean). The product in [RankConvolution.lean](RankConvolution.lean) merges blocks and rejects cycles for all 225 ordered partition pairs.

[ForestReduction.lean](ForestReduction.lean) proves correctness of the forest enumeration and its four-mass reduction for arbitrary lists of naturally weighted edges. An unrestricted proof would still need the implication in Problem 8.1 or another proof of the graph sign. The audit checks the stated theorems and their axiom dependencies. It does not certify the entire manuscript.

[Direction.lean](Direction.lean) proves the exact integer identity and equivalence above on graph counts. Its theorem `ForestDirection.negative_of_expansion` derives the graph sign from a finite phase expansion with specified matching data. The construction of that expansion for cactus interiors, including the two-path minor formula and the spectral decomposition, is proved in the manuscript. No such construction for arbitrary graphs is claimed.

[ParallelForm.lean](ParallelForm.lean) verifies the elimination identities and assembly of the centered form. [Allocation.lean](Allocation.lean) checks allocation signs and totals. [Hilbert.lean](Hilbert.lean) and [ParallelBudget.lean](ParallelBudget.lean) prove the projected scalar estimate and determinant factorization. [Bridge.lean](Bridge.lean) checks a second factorization. The theorem `BundleSign.negative_of_expansion` takes the Schur and projection data, allocation conditions and a matching identity as hypotheses. Equation (65) explains the matching for a positive bundle. [ParallelCheck.py](ParallelCheck.py) compares the formula with eight graph enumerations and [BridgeCheck.py](BridgeCheck.py) checks sixteen path decompositions in six bundles.

The theorem `ThreePaths.negative` has no such hypotheses. It verifies the graph enumeration, expands the polynomial and proves nonnegativity for all six attachment weights and both marked weights in the natural numbers. The six path edges are fixed at weight one.

The audit builds 40 Lean files and prints the axiom dependencies of 163 distinct declarations. They use at most `propext`, `Classical.choice` and `Quot.sound`. The exact graph examples include [12 forests](ForestPinCheck.py), [14 unicyclic interiors](CycleCheck.py), [four cacti with nonzero correction](CactusCheck.py) and [two-pole and vertex-sum checks](TerminalCheck.py).

## Reproduction

Lean 4.36.0 with its standard library suffices. The script builds in a fresh temporary directory with `--trust=0`. Python 3.12 and SymPy 1.14 were used for the polynomial calculations.

```sh
sh check-lean.sh
python3 -m pip install -r requirements.txt
python3 ForestCertificate.py
python3 MatrixBarrier.py
python3 MatrixCheck.py
python3 DoubleStar.py
python3 ProfileCheck.py
python3 TriangleCheck.py
python3 ForestPinCheck.py
python3 CycleCheck.py
python3 CactusCheck.py
python3 TerminalCheck.py
python3 ParallelCheck.py
python3 BridgeCheck.py
python3 ObstacleCheck.py
python3 RCcheck.py
pdflatex -halt-on-error ForestCorrelations.tex
pdflatex -halt-on-error ForestCorrelations.tex
```

[Verification logs](checks/) include the Lean audit and outputs from the fourteen Python programs. No numerical optimizer or graph sample is used in the interval covering proof.

## Related documents

- [Correlations_forets.pdf](Correlations_forets.pdf) · [French source](Correlations_forets.tex). Earlier research note with the original restricted matrix example. Its description of Lean coverage predates the expanded development.
- [RCproof.pdf](RCproof.pdf) · [English source](RCproof.tex). Separate note on wheels, excluded minors and the random-cluster model. See also [Bado on uniform wheel forests](https://doi.org/10.1016/j.spl.2026.110960) and [Soga on weighted wheels](https://github.com/OpenRSI-Foundation/physics-commons/issues/150).
- The main paper cites [the matrix method](https://hexagonmath.org/2612.02026v1), Schubr’s [three-terminal inequality](https://doi.org/10.5281/zenodo.25313022) and [rank-one replacement](https://doi.org/10.5281/zenodo.25314130), [Chen’s covered pairs](https://github.com/OpenRSI-Foundation/physics-commons/issues/782) and [Titov’s gluing method](https://github.com/OpenRSI-Foundation/physics-commons/issues/1068).

OpenAI Codex assisted with mathematical exploration, literature review, writing and implementation. No priority claim is made.
