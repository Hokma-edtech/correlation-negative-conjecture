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

## The open inequality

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

## What Lean verifies

The conclusion of `ExactTerminal.negative` holds for **any finite list** of admissible rational pieces and any two nonnegative rational marked weights. The constructors in [Stars.lean](Stars.lean) encode single stars, aligned double stars, and three-contact tables satisfying the two inequalities in equation (11) of the manuscript. The latter inequalities are hypotheses on the local data. The star tables come from direct enumeration in [StarsEnumeration.lean](StarsEnumeration.lean). The product in [RankConvolution.lean](RankConvolution.lean) merges blocks and rejects cycles for all 225 ordered partition pairs.

[ForestReduction.lean](ForestReduction.lean) proves correctness of the forest enumeration and its four-mass reduction for arbitrary lists of naturally weighted edges. An unrestricted proof would still need the implication in Problem 8.1 or another proof of the graph sign. The audit checks the stated theorems and their axiom dependencies. It does not certify the entire manuscript.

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
python3 RCcheck.py
pdflatex -halt-on-error ForestCorrelations.tex
pdflatex -halt-on-error ForestCorrelations.tex
```

[Verification logs](checks/) include the Lean audit and outputs from the seven Python programs. No numerical optimizer or graph sample is used in the interval covering proof.

## Related documents

- [Correlations_forets.pdf](Correlations_forets.pdf) · [French source](Correlations_forets.tex). Earlier research note with the original restricted matrix example. Its description of Lean coverage predates the expanded development.
- [RCproof.pdf](RCproof.pdf) · [English source](RCproof.tex). Separate note on wheels, excluded minors and the random-cluster model. See also [Bado on uniform wheel forests](https://doi.org/10.1016/j.spl.2026.110960) and [Soga on weighted wheels](https://github.com/OpenRSI-Foundation/physics-commons/issues/150).
- The main paper cites [the matrix method](https://hexagonmath.org/2612.02026v1), Schubr’s [three-terminal inequality](https://doi.org/10.5281/zenodo.25313022) and [rank-one replacement](https://doi.org/10.5281/zenodo.25314130), [Chen’s covered pairs](https://github.com/OpenRSI-Foundation/physics-commons/issues/782) and [Titov’s gluing method](https://github.com/OpenRSI-Foundation/physics-commons/issues/1068).

OpenAI Codex assisted with mathematical exploration, literature review, writing and implementation. No priority claim is made.
