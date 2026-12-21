# Edge correlations in weighted random forests

[Cycle bounds and the failure of Wagner’s formula](CycleBounds.pdf) · [Earlier cycle manuscript](Eight.pdf) · [Layered networks and cycle bounds](HighFugacity.pdf) · [Structural reductions](Submission.pdf) · [Technical companion](ForestCorrelations.pdf) · [Lean audit](checks/LeanLog.txt)

For a finite multigraph, choose an unrooted spanning forest with probability proportional to the product of its edge weights. The empty forest has weight one. The weighted Kahn–Grimmett–Winkler conjecture asks whether the indicators of any two distinct edges have nonpositive covariance.

**Status.** The general conjecture remains open here. The mathematical arguments are in the articles. Programs and verification logs are kept separately. The [technical companion](ForestCorrelations.tex) includes the computer-assisted bound 81/80.

* The weighted sign holds for **every pair in a common block on at most nine vertices**. Theorem 1.1 of [Cycle expansions](Eight.pdf) gives a quantitative bound for all pairs through eight vertices. Theorem 5.3 extends the bound to disjoint edges on nine vertices. For incident edges the sign follows from [Purbhoo, Theorem 1.2](https://arxiv.org/abs/2612.21051). Theorem 1.2 gives the same quantitative bound in **arbitrary size** when deleting the endpoints of the two marks leaves no two vertex-disjoint edges of positive activity. In particular all graphs with a vertex cover of size at most three satisfy the weighted sign, including every subgraph of $K_{3,N}$.
* Theorem 5.5 and Corollary 5.6 of [Cycle expansions](Eight.pdf) give a path lower bound after splitting a vertex and prove monotonicity of the normalized energy for **any number of terminals with at most seven exterior vertices**. Theorem 5.7 treats two nonadjacent terminal sets when at most seven vertices remain after both identifications. Corollary 5.8 reduces a possible ten-vertex failure to at most 29 edges, with neither tested edge in a triangle.
* Proposition 4.1 in the same paper disproves the cycle sum of squares conjecture attributed to Wagner in Erickson's thesis, even for arbitrary vector coefficients on those supports. The eight-vertex Möbius ladder satisfies the correlation inequality.
* Theorem 1.3 of [the layered networks article](HighFugacity.pdf) proves the sign **at every common scale when $n\le 2k+6$**. Here $n$ is the size of the common block and $k$ is the order of vanishing of the covariance at infinite fugacity. A violation therefore requires $n\ge\max(10,2k+7)$.
* Theorem 13.3 replaces a marked harmonic triple by at most two vertices, with arbitrarily many exterior neighbours. The link between the new vertices has activity $\max(0,(1+s)^2 z+s(1+s)y-s^2)$ in one of the tests. Corollary 13.4 settles two separated triples on ten vertices with arbitrary edges among the four remaining vertices. The sign is strict when the marks lie on a common cycle.
* Theorem 13.2 reduces the existence of a violation with $n\le 2k+d$ to at most $\max(d+4,3d-10)$ vertices for each fixed integer $d\ge 7$. Corollary 13.5 reduces the range $d=7$ to **eleven vertices with $k=2$**. The sizes of the first voltage support, the intervening vertices and the second support must be $(3,4,4)$ or $(4,3,4)$ up to reversal in a smallest violation in that range. The unrestricted conjecture also includes cases outside this range, such as $n=10$ with $k=0$ or $1$.
* Proposition 13.6 reduces the remaining harmonic splits for fixed merged activities to at most six quadratic tests on one side or twenty-five tests of degree at most four on the two sides. The coefficients still vary with those activities. Proposition 13.7 proves the sign on an eleven-vertex family of type $(4,3,4)$ with independent scales, arbitrary harmonic splits of the specified rows, independent terminal permutations and all direct terminal weights.
* Theorem 13.10 gives a separate reduction for fixed voltages and exterior rows. On the ten-vertex auxiliary graph one interior pair of links can be moved to its boundary, and both pairs can be moved there with at most three contacts. **Conditional on excluding the ten-vertex alternative**, the four interior parameters of the two-support case reduce to five scalar tests. Corollary 13.20 also eliminates the three direct activities by at most forty small linear systems. The remaining data vary continuously.
* Theorem 13.19 proves the sign unconditionally for an eleven-vertex family with voltages $(3,-1,1,-1/2)$ and twelve independent parameters on each side, plus arbitrary nonnegative direct activities. This family allows both signs on the interior vertices. Its three attachment columns on each side lie in the cone specified in the theorem.
* Theorem 11.2 replaces a marked triple having three exterior neighbours by at most one new vertex in a violating graph. Theorem 11.3 proves the sign for a marked harmonic triple against an exterior edge on up to eight vertices, using an exact polynomial expansion and three additional squares.
* At every positive activity, a counterexample minimizing either the number of edges or the number of vertices cannot have a rank-one cut on at most three terminals per side separating the tested edges. Under local probe tests, a violation transfers to a three-edge matching. Another replacement identifies a pair and retains two crossing edges.
* At common activity $x$, two edges on a common cycle have strictly negative covariance if $(m-n)x(2+x)\le 1/2$, with $m,n$ the numbers of edges and vertices of their block. The weighted test can ignore a spanning tree after contracting each common cycle.
* [Kortchemski, Theorems 1.1 and 1.2](https://hexagonmath.org/2612.02155v1) gives the sign at sufficiently large fugacity and the order bound by distance. The paper below gives a boundary proof, an edge count, and criteria covering the entire ray. Kortchemski's [Lean formalization](https://github.com/igor-kortchemski/large-fugacity-spanning-forests/) is separate from the checks in this repository.

## Cycle bounds and the failure of Wagner’s formula for random forests

[Article](CycleBounds.pdf) · [LaTeX](CycleBounds.tex) · [Verification record](checks/CycleBoundsLog.txt)

This paper supersedes the overlapping parts of the longer cycle manuscript below. That manuscript also treats terminal energies and marked triangles. The two texts share results and should not be counted as separate contributions on the same theorems.

* Theorem 1.1 separates Wagner’s cycle formula from unrestricted monomial-weighted sums of squares on a single pair of edges of the eight-vertex Möbius ladder. The obstruction is minimal in both order and size. [Coefficient comparisons](WagnerGramCheck.py) and [independent polynomial expansion](LadderIdentity.py) check the counts and the unrestricted representation.
* Theorems 1.2 and 3.1 bound the difference by the sum over all common cycles through nine vertices, and give a stronger path weight for incident marks in any order. The incident proof is combinatorial. [Finite examples](IncidentPaths.py) test the equality condition.
* Theorem 1.3 proves the signed formula whenever deleting the marked endpoints leaves matching number at most one. [ReducedCycles.py](ReducedCycles.py) checks 200 orbits through eight vertices and 17 extra orbits for this arbitrary-order result.
* The appendix uses [NineDegreeTwelve.cpp](NineDegreeTwelve.cpp) for 4,627 orbits after the two highest degrees have been removed analytically. The determinant and signed cycle checks are those listed below.

Run `sh VerifyCycleBounds.sh` from this directory with Python 3.10 or later and a C++17 compiler. The script uses a temporary directory. Set `NINE_JOBS=1` to run the seven interpolation grids sequentially. The Lean modules below verify particular algebraic and counting steps. The paper as a whole is not formalized in Lean.

## Cycle expansions and negative edge correlation in weighted spanning forests

[Article](Eight.pdf) · [LaTeX](Eight.tex)

For cycles $C$ through the two marks and the forest partition function $Z$, Theorems 1.1, 1.2 and 5.3 give

$$
Z_e Z_f-ZZ_{ef}\ \ge\ \sum_{C\ni e,f} w^{C\setminus\{e,f\}} Z_{G/C}^2 .
$$

In these cases, with positive activities, covariance is strictly negative exactly when the marks lie on a common cycle. Theorem 1.2 allows a star or a triangle with arbitrarily many isolated vertices **in the induced graph after deleting the marked endpoints**. All attachments to the endpoints are free.

| Result | Verification |
| --- | --- |
| Lemma 2.1 | [HarmonicTriple.cpp](HarmonicTriple.cpp) performs the two full integer expansions for [incident marks](checks/IncidentEightLog.txt) and [disjoint marks](checks/HarmonicTripleLog.txt). [EightCyclesCheck.py](EightCyclesCheck.py) compares the 3,696 nonzero remainder coefficients, the six oriented sums and the [multiplicities of the reserved squares](checks/EightCyclesLog.txt). |
| Lemmas 3.1 and 3.2, Theorem 1.1 | [EightCycles](EightCycles.lean) verifies the four-square identity and its sign. [EightAssembly](EightAssembly.lean) checks the weighted square comparison for any list of activities and the final bound given the cycle identities and the allocation of the remaining terms. The large coefficient expansion is external to Lean. |
| Proposition 4.1 | [WagnerCounts](WagnerCounts.lean) checks the 1,024 edge masks of the Möbius ladder and all six coefficient equations in the Lean kernel. [WagnerGram](WagnerGram.lean) proves the numerical contradiction from these equations and positive semidefiniteness constraints. The unit-vector argument is on paper. [WagnerGramCheck.py](WagnerGramCheck.py) independently checks the [counts](checks/WagnerGramLog.txt). |
| Proposition 5.1 and Corollary 5.2 | [NineLiftCheck.py](NineLiftCheck.py) expands the rank-one substitution. [NineRemainder.cpp](NineRemainder.cpp) compares [4,627 degree-twelve and 137,255 degree-thirteen orbits](checks/NineLiftLog.txt) exactly. The other degrees and the reductions by vertex degree are proved in the paper. |
| Theorem 5.3 | [NineBlocks.py](NineBlocks.py) checks the [six orders of the cycle substitutions](checks/NineBlocksLog.txt). [NineCharges.py](NineCharges.py) verifies the signed contact formulas, [103,040 sign comparisons and the charges on 3,150 sets](checks/NineChargesLog.txt). [NineContact](NineContact.lean) proves the scalar lift identities and a weighted quadratic form estimate for lists given the local polarization inequalities. |
| Lemma 5.4 | [NinePositiveCheck.py](NinePositiveCheck.py) expands the transformed matrix over integer Laurent polynomials, checks the degrees and row norms, and runs [NineGrid.cpp](NineGrid.cpp) over seven primes. Of [6,343,618 nonzero coefficients](checks/NinePositiveLog.txt), 630 are negative. They belong to 438 disjoint groups with 114 representatives. [NineBinaryData.py](NineBinaryData.py) reconstructs the Lean inputs from the interpolated coefficients. |
| Binary forms and determinant | [NineBinary](NineBinary.lean) proves the two translation tests over linearly ordered commutative rings. [NineBinaryData.nonnegative](NineBinaryData.lean) verifies all 114 lists in the kernel. [NineCertificate](NineCertificate.lean) proves the numerical bounds, uniqueness of the centered reconstruction and strict positivity given the grouped expansion. The graph enumeration, matrix entries, interpolation, extraction of groups and inertia argument remain outside Lean. |
| Theorems 5.5 and 5.7, Corollary 5.6 | [SplitEnergy](SplitEnergy.lean) checks the grouping identities for zero, one and two selected arms, the derivative at zero and variance algebra. [EnergyCheck.py](EnergyCheck.py) checks [six exact examples](checks/EnergyLog.txt) including simultaneous splits with signed activities. The projection of the full cycle expansion and the contact count are proved in the paper. |
| Corollary 5.8 | [MarkedTriangle](MarkedTriangle.lean) checks the polynomial identities and the minimum obstruction. The application of the terminal energy theorem and the edge count are on paper. |
| Section 6 and Theorem 1.2 | [CycleDegree](CycleDegree.lean) checks the scalar cancellations, star-or-triangle classification and degree counts, including the induction for all orders under the base, degree, deletion and contraction hypotheses. The determinant interpretation and the graph identities supplying these hypotheses are proved on paper. Corollary 6.3 uses Purbhoo's adjacent-edge result. |

## Negative edge correlation in spanning forests with layered structure

[Article](HighFugacity.pdf) · [LaTeX](HighFugacity.tex)

For two edges on a common cycle let $n,m$ count the vertices and edges of their block. Theorem 1.1 gives

$$
-\mathrm{Cov}_{\lambda w}(X_e,X_f)/(w_e w_f)
= a\lambda^{-k}+O(\lambda^{-k-1}),\qquad
a>0,\quad 2k+2\le n,\quad 4k+2\le m .
$$

The index is the number of boundary enlargements before the voltage across $f$ becomes nonconstant on the current boundary. A differential identity with a mixed second derivative prevents lower-order remainders from contributing to the leading sign. The counts are sharp. Theorem 1.3 gives nonpositive covariance **for every $\lambda>0$ if $n\le 2k+6$**. Theorem 8.1 also covers chains of layers of size at most three with rank-one crossing weights, for the two end marks. Edges in different blocks are independent.

| Result | What is checked |
| --- | --- |
| Lemmas 2.2 and 4.1, Proposition 5.1 | [BoundaryWard](BoundaryWard.lean) proves the contraction from cofactor relations, including the mixed term. [HarmonicStep](HarmonicStep.lean) checks the finite sum of squares and its kernel implications. [Transmission](Transmission.lean) checks propagation, detection and the two counting bounds from their local hypotheses. The graph construction, matrix identities and analytic argument are on paper. |
| Corollary 7.1 and Section 15 | [ChainLayer](ChainLayer.lean) checks the product rule, four-cycle polynomial and positivity. [HighActivity](HighActivity.lean) derives the threshold from a positive leading coefficient and a finite tail of arbitrary signs. |
| Theorem 8.1 | [LayerCone](LayerCone.lean) treats the fifteen generators and terminal pairing. [Crossing](Crossing.lean) proves the twelve sign inequalities. [LayerTransfer](LayerTransfer.lean) proves the sign for a list of nonnegative transfers over an ordered field. The interpretation of the five states as forest partitions is proved in the paper. |
| Theorem 8.4 | [DecoratedChain](DecoratedChain.lean) proves the sign for lists of three-terminal tables and rank-one transfers. The identification with arbitrary networks inside layers and the bounds on each table are on paper. |
| Theorems 8.5 and 8.6, Corollary 8.7 | [RankOneCut](RankOneCut.lean) checks the kernel and the threshold. [CutMatching](CutMatching.lean) proves the cyclic selection and the strict comparison given the derivative bounds. The forest interpretation, probability bounds and minimality argument are in the paper. [CutCheck.py](CutCheck.py) verifies the [two crossing formulas](checks/CutLog.txt) on 25 pairs of partitions. |
| Proposition 8.8 and Corollary 8.9 | [ContractMatching](ContractMatching.lean) verifies the inequality for the matching with a pair identified. The ordering argument and graph contraction are on paper. [CutCheck.py](CutCheck.py) also checks 225 forced matching cases. |
| Proposition 10.3 | A failure with $n\le 2k+5$ would yield a nine-vertex failure with $k=2$ and two triples separated by a third. The reduction is on paper. Theorem 10.8 excludes this family for all admissible weights. |
| Proposition 10.4 and Corollary 10.5 | [TerminalCap](TerminalCap.lean) proves the derivative test from direct and star probe inequalities. The two candidate parameter values are justified on paper. [CutCheck.py](CutCheck.py) checks the worked example with a negative derivative, including the exact margin 8848/37179. |
| Proposition 10.6 | [Nine](Nine.lean) checks translation, the two square identities, bounds on their linear terms and the final sign implication. [Average](Average.lean) constructs the convex mixtures and proves the comparison from the estimates on the individual directions. The identification of the directions, permutations and partition compatibility are on paper. |
| Lemma 10.7 and Theorem 10.8 | [BalancedArm](BalancedArm.lean) proves the two sign cases from scalar coefficient hypotheses. [BalancedArm.cpp](BalancedArm.cpp) verifies those polynomial signs using integer arithmetic with exponent and overflow checks. Its [calculation](checks/BalancedArmLog.txt) is separate from Lean. [NineCheck.py](NineCheck.py) compares the four summands with independent forest counts on [36 weighted instances](checks/NineLog.txt). The reduction from graphs to these statements and the proof of Theorem 1.2 are not formalized end to end. |
| Proposition 10.9 | The comparison also handles a four-vertex interior for every scale $\lambda>0$ and every parameter $w\ge2$. [FourCap](FourCap.lean) checks the coefficient lists in the Lean kernel, proves the polynomial evaluation rules and verifies failure of the balancing step at scale one for $w=33$. [FourCapFamily](FourCapFamily.lean) checks the two-variable coefficients, the square identity and the leading term in the extension. [FourCapCheck.py](FourCapCheck.py) reconstructs both sets of Lean inputs from the graph and [checks](checks/FourCapLog.txt) a family of ten-vertex blocks with $k=2$ for all $w\ge2$. This family lies at $n=2k+6$. Theorem 1.3 now covers the full range $n\le 2k+6$. |
| Proposition 10.10 and Corollary 10.11 | [ShiftedCriterion](ShiftedCriterion.lean) proves the square completion and the two comparison bounds. [ShiftCheck.py](ShiftCheck.py) verifies the expansion and [45 polynomial sign tests](checks/ShiftLog.txt) for a family where both earlier tests can fail. [ShiftTables](ShiftTables.lean) checks the 45 coefficient tests in the Lean kernel and [ShiftTablesCheck.py](ShiftTablesCheck.py) matches the [ten inputs](checks/ShiftTablesLog.txt) to the graph counts. |
| Lemma 11.1 and Theorem 11.2 | [ArmReduction](ArmReduction.lean) proves the concavity argument, the activity bound, the star identities and the final correction from scalar hypotheses. [ArmReduction.cpp](ArmReduction.cpp) checks the [endpoint coefficient inequality](checks/ArmReductionLog.txt), including 23 negative coefficients covered by their 46 neighbours. The terminal realization and use of probe tests are on paper. |
| Theorem 11.3 and Corollary 11.4 | [HarmonicTriple.cpp](HarmonicTriple.cpp) expands the weighted eight-vertex forest difference and 5,673 cycle squares by permutation orbits. [HarmonicTripleCheck.py](HarmonicTripleCheck.py) verifies the four shears and [matches the 463 normalized monomials](checks/HarmonicTripleLog.txt) to the four cyclic classes in [HarmonicTriple](HarmonicTriple.lean). Lean proves the identity for these classes and the sign of the three remaining squares. The forest expansion and the reduction by row operations are separate. |
| Lemma 11.5 and Proposition 11.6 | [TriplePair](TriplePair.lean) verifies the diagonal formulas, the cofactor identity and 286 positive coefficients in the residual. The variance decomposition and matrix-tree argument are on paper. The large scale here applies only to the direct terminal edges. |
| Lemma 12.1, Proposition 12.2 and Corollary 12.3 | [TripleConnection](TripleConnection.lean) checks the derivative numerator, translation and sum of squares. [FirstCrossing](FirstCrossing.lean) checks the outgoing minors, their bounds and the count at equality. The placement of the networks and the harmonic argument are on paper. |
| Theorem 12.4 and Corollary 12.5 | [ScalarCut](ScalarCut.lean) verifies the density polynomial, the centered derivative and its sign change. The Schur complement, Laplace transform and integration are on paper. These results allow arbitrarily many contacts on the opposite side of a rank-one cut. |
| Lemma 13.1, Theorems 13.2 and 1.3 | [TwinBoundary](TwinBoundary.lean) proves preservation of the order up to a loss of one from local extension and support hypotheses, and checks the arithmetic for the size reduction. The graph replacements, minimality, hypotheses on the voltages and size exclusions are on paper. |
| Theorem 13.3 | [TripleCount](TripleCount.lean), [ShiftIdentity](ShiftIdentity.lean), [TripleBridge](TripleBridge.lean) and [TripleTable](TripleTable.lean) count attachments on arbitrary lists of exterior trees and prove the merging and redistribution identities. [ShiftWeights](ShiftWeights.lean) bounds the unmarked sums, [ShiftProbe](ShiftProbe.lean) compares the determinants, and [TripleCompression](TripleCompression.lean) proves the scalar inequalities including the negative shift case. |
| Corollary 13.4 | [TripleApplication.sign](TripleApplication.lean) combines these steps for weighted lists of exterior forests with fixed row totals, under five explicit tests on smaller graphs. The identification of the lists with actual graph forests, the eight-vertex input, strictness, and the two successive applications are on paper. [TripleApplicationCheck.py](TripleApplicationCheck.py) compares direct counts on ten vertices with the replacement for [four rational examples](checks/TripleApplicationLog.txt) including all three signs of the shift. |
| Corollary 13.5 | [NineCertificate.next_range](NineCertificate.lean) verifies the size alternatives given the smaller sign results, support counts and replacement exclusions in the proof. The transfer between graphs is on paper. |
| Proposition 13.6 | [FourSegments](FourSegments.lean) proves the normalization identity for lists of trees, the bracket decomposition and the scalar sign implication. The voltage and polygon arguments are on paper. |
| Proposition 13.7 | [FourSegmentsCheck.py](FourSegmentsCheck.py) computes the two pentagons, forest tables, exterior products and [2,986 allocations](checks/FourSegmentsLog.txt) by exact arithmetic. [FourSegmentsData](FourSegmentsData.lean) checks all 1,073 primitive triples in the kernel and proves the corresponding binary inequalities for natural arguments. [FourSegments.absorb](FourSegments.lean) proves the monomial estimate over ordered commutative rings under the discriminant condition. The extraction from the graphs and the counts of repeated uses are external. [FourSegmentsTrees.py](FourSegmentsTrees.py) independently [compares the two orders](checks/FourSegmentsTreesLog.txt) with tree minors and the partition of the eleven vertices into forest components. |
| Proposition 13.8 and Lemma 13.9 | [LinkReduction](LinkReduction.lean), [HarmonicLink](HarmonicLink.lean) and [OppositeLink](OppositeLink.lean) prove the bracket identities and scalar inequalities under the stated moment bounds. [LinkCheck.py](LinkCheck.py) gives [eight exact tests](checks/LinkLog.txt). The conditional forest counts and the comparison with smaller graphs are on paper. |
| Theorem 13.10 and Corollary 13.20 | [BoundaryTests](BoundaryTests.lean) proves the increment and correction identities, the conditional bounds and the implication from the five values given the sign implications on each ray. The mixed energy theorem and the simplex minimization are used on paper. [BoundaryCheck.py](BoundaryCheck.py) evaluates [six pairs of examples](checks/BoundaryLog.txt) with exact interpolation and rational elimination. It does not establish the ten-vertex hypothesis. |
| Lemma 13.11 through Corollary 13.13 | [NullStar](NullStar.lean) proves the scalar shift and null-direction implications from the discriminant and probe inequalities. |
| Proposition 13.14 and Corollary 13.15 | [TwoStar](TwoStar.lean) and [TwoStarFamily](TwoStarFamily.lean) check the cubic criterion, its sign transfer and denominator clearing. [TwoStarCheck.py](TwoStarCheck.py) verifies the [integer coefficient rectangles](checks/TwoStarLog.txt) outside Lean. |
| Proposition 13.16 and Corollary 13.17 | [Lorentz](Lorentz.lean) and [LorentzCone](LorentzCone.lean) check the translated form and the product comparison. [LorentzCheck.py](LorentzCheck.py) verifies the [interval and small-scale coefficients](checks/LorentzLog.txt). |
| Proposition 13.18 and Theorem 13.19 | [ContactCone](ContactCone.lean) computes the 1,690 generator coefficients from the three-terminal compatibility rule in the Lean kernel and proves the mixture implication for natural multiplicities. [ContactConeCheck.py](ContactConeCheck.py) separately verifies [158,323 coefficient vectors](checks/ContactConeLog.txt) by exact integer arithmetic. Graph enumeration and the passage to arbitrary real cone weights are outside Lean. |
| Theorem 14.1 | [Outside](Outside.lean) proves the marked series identity, the counting bound and the scalar estimates given the block inequalities. Path switching and the injection are on paper. [OutsideCheck.py](OutsideCheck.py) tests [279,670 coefficients](checks/OutsideLog.txt) across 6,921 marked blocks and the grouped forest inequality for all spanning forests of each contracted example. |
| Independent counts | [HighActivityCheck.py](HighActivityCheck.py) compares electrical propagation with exact forest counts in [8,777 labelled cases](checks/HighActivityLog.txt) through six vertices, four chains of complete graphs and two networks with rational weights. [LayerCheck.py](LayerCheck.py) checks all [25 transition polynomials](checks/LayerLog.txt) by enumerating the 512 subsets of a bipartite cut for each input state. It also checks the ten-vertex example, whose Rayleigh difference has degree 13 and leading coefficient 810000. |

## Triangle removal and edge correlations in random spanning forests

The [article](Submission.pdf) ([LaTeX](Submission.tex)) uses two disjoint test edges 01 and 23. The background is the graph after deleting them. Direct cross edges are 02, 03, 12 and 13. Single-pair masses include paths through the interior and are divided by the mass of the discrete partition. In particular setting a direct activity to zero need not set its single-pair mass to zero.

| Article | Result | Scope of the checks |
| --- | --- | --- |
| Theorems 1.1 and 1.2 | If a violation exists, a graph with the fewest edges can be chosen with triangle-free background and the direct cross edges forming a matching. The matching reduction preserves strict violations of any uniform bound with factor at least one. | [IncidentDirect](IncidentDirect.lean) checks the descent and ratio comparison. [TriangleMove](TriangleMove.lean) checks the second variation, the star equation and cancellation. The graph replacement, the attachment derivative and attainment are proved in the article. |
| Proposition 4.2 | At a maximizing minimum-edge failure the contrasts of all pairs of background edges are weighted squared Euclidean distances, with a strictly positive lower bound depending on the excess. | [PairGeometry](PairGeometry.lean) checks the Hessian entries, constructs the deletion or contraction comparison, and derives the separation bound given the boundary inequalities. |
| Proposition 4.3 | A triangle containing a tested edge in a smallest failure forces a negative energy derivative after deleting the triangle. | [MarkedTriangle](MarkedTriangle.lean) verifies the scaling and the sign implications. |
| Lemma 4.4 through Proposition 4.11 | Each tested edge in a smallest failure belongs to at most one triangle. The two possible triangles are vertex-disjoint. Deleting both endpoints of one mark leaves a two-connected block with at most one leaf. An untested side with at most three contacts can be compressed to at most three edges. | [Promotion](Promotion.lean), [SharedTriangle](SharedTriangle.lean), [PendantReduction](PendantReduction.lean) and [InterfaceMove](InterfaceMove.lean) check the scalar identities and comparison steps. The terminal identifications, stability argument and block decomposition are on paper. |
| Theorem 4.12 and Corollary 4.13 | At a fixed-vertex maximum, no unmarked vertex has a neighbourhood contained in another vertex's closed neighbourhood. A mutually tight subset contributes at most one quarter of the contrast around the vertex. | [TightPairs](TightPairs.lean) checks the first-step identity, the separation contradiction and the weighted inequality from the local assumptions. |
| Theorem 5.1 | For fixed interior data, the stronger bound by a squared determinant reduces to four half-line quadratics. A six-vertex graph has a negative initial slope but a strictly positive minimum. | [DirectRemainder](DirectRemainder.lean) checks the two interpolation formulas and the sufficient quadratic test. [DirectSlope](DirectSlope.lean) enumerates the example in the kernel. |
| Propositions 6.1 and 6.2 | If both axes are nonnegative but the interior of a matching fails, then the centered coefficient is less than $-24DE$, the sums of contraction defects are strictly ordered, and the complementary pair masses obey a strict imbalance bound. | [CenteredQuartic](CenteredQuartic.lean) and [Imbalance](Imbalance.lean) take the secant signs or the stationary point data as hypotheses. The existence arguments are in the article. |
| Theorem 6.3 and Corollary 6.4 | The difference between the two sums of defects is twice a covariance difference on the interior. For nested planar attachment profiles four univariate tests decide the original sign. | [InteriorCovariance](InteriorCovariance.lean) verifies cancellation, polarization, the scalar variance inequality at the chosen shift and the orientation signs. The forest conditioning and the matrix stability input are in the article. |
| Propositions 6.5 and 7.1 | A nine-vertex graph excludes monotone removal of an opposite edge for the normalized difference. Increasing only the all-connected mass gives an abstract table separating the sixth test from the other five, even under matrix stability after adding two same-side activities. | [Opposite](Opposite.lean) checks the suppressed graph and the sign tests. [OppositeCheck](OppositeCheck.py) counts the original graph. [MatrixOppositeCheck](MatrixOppositeCheck.py) checks the rational Gram identity and positivity. The perturbed table supplies no graph counterexample. |
| Theorem 7.2 | The example still satisfies the triple and pairing inequalities after adjoining any external graph, including tests requiring additional singleton blocks. | [PortTests](PortTests.lean) checks the mixture, quotient and product identities and their scalar signs. The stability argument and induction on added vertices are in the article. |
| Theorem 8.1 | Every realization of the modified table needs a connected interior component with at least four vertices meeting all four terminals. | [CenteredSignCheck.py](CenteredSignCheck.py) expands the three cases with integer coefficients. The largest has [229,294 nonzero coefficients](checks/CenteredSignLog.txt). [CenteredMoment](CenteredMoment.lean) checks the polynomial identity and obstruction given the component signs. |
| Proposition 8.2 and Theorem 8.3 | A centered derivative is a sum of four interior moment terms. The last two can each be negative on paths. A bound controls their combined contribution and gives the sign for componentwise proportional profiles on three of the terminals. | [CenteredMoment](CenteredMoment.lean) and [MomentBounds](MomentBounds.lean) check the product rule, determinant expansion and discriminant step. [CenteredExamplesCheck.py](CenteredExamplesCheck.py) verifies the path values. The Schur complement, analytic bounds and cycle expansion are on paper. |
| Proposition 8.4 | Any realization needs a four-contact component with independent profiles on 2 and 3, and one with independent profiles on 0 and 1. These components may differ. | [PinDerivative](PinDerivative.lean) checks the scalar identities. [PinDerivativeCheck.py](PinDerivativeCheck.py) recovers the increasing function by marginalizing the table directly. |

**What remains open.** The four-terminal table in Proposition 7.1 has $\kappa_0=1787330/29791>0$. Realizing it by a weighted graph would disprove the conjecture after two edge additions. Proving $\kappa_0\le 0$ for all graphs would exclude this particular construction. The universal correlation inequality would still require a separate argument.

[CenteredQuarticCheck.py](CenteredQuarticCheck.py) checks both axes and the centered coefficient for 354,875 choices of the other activities. The two test activities 01, 23 and the two opposite activities 02, 13 remain arbitrary nonnegative reals. All 46,656 assignments on five vertices with other weights in 0–5, 177,147 on six vertices in 0–2 and 131,072 on seven vertices in 0–1 have $C\ge 1/2$. These [exact finite checks](checks/CenteredQuarticLog.txt) do not bound $C$ for general graphs.

## Results in the technical companion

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
| Proposition 8.8 and Corollary 8.9 | [ContractMatching](ContractMatching.lean) verifies the inequality for the matching with a pair identified. The ordering argument and graph contraction are on paper. [CutCheck.py](CutCheck.py) also checks 225 forced matching cases. |
| Proposition 10.3 | Three two-edge paths of unit edge weight, six independent attachment weights and two variable marked weights. | [ThreePaths.lean](ThreePaths.lean) proves the sign directly from the edge list for all eight nonnegative integer parameters. |
| Section 10.6 | The path identity fails as a lower bound on a five-edge piece. Its exact remainder in one direction is $-16/14415$. | [Obstacle.lean](Obstacle.lean) and [ObstacleCheck.py](ObstacleCheck.py) compute this obstruction independently. |
| Theorem 11.2 and Corollary 11.3 | Eliminating a vertex by a random Schrödinger operator leaves one random scale. Assuming the sign on smaller graphs gives monotonicity when scaling a whole star. | [StarCheck.py](StarCheck.py) compares the integrals with exact forest counts. The probability argument is on paper. |
| Theorem 12.2, Proposition 12.3 and Theorem 12.4 | A random electrical network gives two derivative formulas. The auxiliary potential before determinant weighting is conditionally negatively associated. After weighting, a bivariate marginal test is equivalent to the conjecture. | The proof uses a Schur complement and an interpolation of Laplace transforms. The two measures are different. |
| Section 13 | A minimal failure needs an interior component with nonproportional attachments on both sides. The section proves two crossed-path results by compression and rescaling. | [StarSplit.lean](StarSplit.lean), [MixedSides.lean](MixedSides.lean) and [SplitRange.lean](SplitRange.lean) check the scalar and finite sum arguments. |
| Theorems 14.1 and 14.2 | A pole parameter gives an explicit large-activity threshold and a semidefinite test for the entire half-line. | [Pole.lean](Pole.lean) and [TrianglePole.lean](TrianglePole.lean) check the scalar steps. [PoleCheck.py](PoleCheck.py) verifies 32 positive pivots for a crossed example. |
| Theorem 15.1 and Proposition 15.2 | A separation-probability bound proves the exact sign for arbitrary topology. The remaining comparison is between positive semidefinite matrices at a real shift. | [Residue.lean](Residue.lean) checks the decomposition. [ResidueExample.lean](ResidueExample.lean) counts a path on which dropping the diagonal correction gives a negative value. [ResidueCheck.py](ResidueCheck.py) checks twelve examples. |
| Theorem 15.3, Proposition 15.4 and Corollary 15.5 | A spectral argument handles short crossed paths with arbitrary attachments. When deleting the chosen endpoint leaves a connected unicyclic graph, at most one negative eigenvalue is possible. | [TraceForm.lean](TraceForm.lean) checks the two-dimensional determinant and inequality. The spectral representation and range argument are on paper. |
| Theorem 15.7 and Corollaries 15.8–15.9 | A real determinant suffices for the sign when deleting an endpoint leaves a unicyclic graph and the endpoint has three neighbours. Two of those neighbours consecutive on the cycle suffice for all splits. | [DetThree.lean](DetThree.lean) checks the scalar argument after polar decomposition. |
| Theorem 15.10 and Corollary 15.11 | Deleting both endpoints of a crossed edge gives a tree and a two-by-two determinant. This yields the stated support conditions, including attachments on two opposite segments of arbitrary length. | Tree projection and the limiting argument are on paper. |
| Theorem 15.12 and Theorem 15.14 | When deleting a vertex leaves a connected unicyclic graph, there is a sufficient bound in arbitrary degree. Three neighbours on the cycle suffice without a weight bound. | [ResidueBudget](ResidueBudget.lean) proves the diagonal estimate for finite lists. [PhaseSymmetry](PhaseSymmetry.lean) checks the scalar identities for the positive symmetrizer. |
| Theorems 15.15–15.17 and Corollary 15.18 | Two coincident projections of three contacts suffice on a unicyclic graph. A separate test treats distinct projections. In arbitrary degree, two vertices may separate the exceptional attachment ratios from all contacts. | [ProjectedContacts](ProjectedContacts.lean) and [Compression](Compression.lean) check scalar identities and estimates. The spectral compression and graph arguments are on paper. |
| Theorems 16.1–16.5 | The sign holds if deleting one endpoint after removing the marks leaves a graph excluding the complete graph on four vertices and the three-sun as minors. A separate local result applies to a surviving rung of a two-layer tree. | [Clifford](Clifford.lean), [Ladder](Ladder.lean), [Volume](Volume.lean), [ThreeSun](ThreeSun.lean) and [Rung](Rung.lean) verify algebraic steps. The graph characterization is on paper. |
| Theorem 16.6 | In the graph left by deleting the two poles, it suffices that the block of the tested edge exclude $K_4$ and the three-sun as minors. This holds for every position of the tested edge. | [Rail.lean](Rail.lean) checks algebra at the cut. [RailCheck.py](RailCheck.py) tests 270 matrix entries and their derivatives. |
| Theorems 17.1, 17.3 and 17.4 | An inverse matrix on vertices and edge labels isolates a cycle term. Testing differences of parallel labels is equivalent to the conjecture. | [Substitution.lean](Substitution.lean), [Precision.lean](Precision.lean) and [ParallelRule.lean](ParallelRule.lean) check identities and the quadratic comparison given the stated adjoint data. |
| Theorems 17.5–17.6 and Corollaries 17.7–17.8 | Series reduction and a leaf identity reduce the stronger matrix order to simple 3-connected graphs after adding the pole edge. The order holds in the indicated excluded-minor class. | [LeafRule.lean](LeafRule.lean) checks the leaf identity. [SeriesRuleCheck.py](SeriesRuleCheck.py) and [LeafRuleCheck.py](LeafRuleCheck.py) compare the formulas with exact counts. |
| Theorem 18.1 and Corollary 18.2 | The sign holds for a complete block with multiplicative edge weights outside the tested edge. For a complete interior, (130) gives a lower bound summed over all orders of contraction. | [Clique.lean](Clique.lean) proves the induction given the compression inequality. [CliqueCheck.py](CliqueCheck.py) tests 74 contracted instances. |
| Theorem 19.1 and Proposition 19.2 | An inertia bound before diagonal correction implies the sign. A sufficient comparison at the negative root is checked on a complete graph on five vertices in Corollary 19.3. | [Response.lean](Response.lean) and [ResponseCheck.py](ResponseCheck.py). |
| Theorem 19.4, Corollary 19.5 and Theorem 19.6 | The normalized residue increases along specified lines in the two endpoint marks. The inertia condition reduces to two convex matrix functions, one per axis. | [Endpoint.lean](Endpoint.lean) and [Axis.lean](Axis.lean) check scalar steps. [EndpointCheck.py](EndpointCheck.py) and [AxisCheck.py](AxisCheck.py) verify the formulas on graph counts. |
| Theorem 19.7 and Proposition 19.8 | A three-coordinate compression yields a cubic discriminant bound. A degree-two transfer works under (140). | [CubicPivot.lean](CubicPivot.lean), [LeafTransfer.lean](LeafTransfer.lean), [CubicPivotCheck.py](CubicPivotCheck.py) and [LeafTransferCheck.py](LeafTransferCheck.py). |
| Proposition 19.9 | A nonpositive order-four determinant suffices. The factorization on four vertices gives the exact sign for every choice of the six weights. | [FourResponse.lean](FourResponse.lean) proves the graph implication and the full four-vertex case for natural weights. [FourResponseCheck.py](FourResponseCheck.py) tests 6,093,689 assignments on larger graphs. |
| Theorem 20.1 and Corollary 20.2 | With the interior fixed and total direct activity bounded, a maximum of $nu/(AB)$ at least one uses at most two of the four direct cross edges. This reduction applies to every uniform factor bound. | [DirectEdges.lean](DirectEdges.lean) proves the scalar contradiction. [DirectEdgesCheck.py](DirectEdgesCheck.py) verifies the contractions and derivatives for fourteen free partition masses. |
| Theorem 20.3 | Six polynomial tests of degree at most four decide the sign for every choice of the six activities on the four marked endpoints of a fixed background. | [DirectPair.lean](DirectPair.lean) proves the two-edge criterion for homogeneous integer weights. [EightVertices.lean](EightVertices.lean) proves all six tests on tables computed by [DirectPairCheck.py](DirectPairCheck.py). |
| Theorems 21.1 and 21.3, Corollary 21.2 | Series and parallel formulas give a spherical representation of the normalized response, strict signs for assemblies of positive edges and Wheatstone bridges, and projected Gram formulas in two graph classes. | [Composition.lean](Composition.lean) and [ZeroPhase.lean](ZeroPhase.lean) check the composition algebra, trace identities and projection. |
| Theorem 22.1, Corollary 22.2 and Proposition 22.3 | A signed Laplacian bound implies the pinned matrix inequality. A skew square proves the bound for forests and for specified cactus tests. | [SplitLaplacian.lean](SplitLaplacian.lean) verifies the algebraic reduction including the reconstruction square. The skew square is proved on paper. |
| Lemma 22.4 and Theorems 22.5–22.6, Corollary 22.7 and Theorem 22.8 | A positive partial fraction expansion restricts failures of the stronger split test. Proportional vertex splitting gives a quantitative matrix bound on multiplicative cliques. Universal full inertia is equivalent to the cycle comparison on the indicated 3-connected graphs. | [CrossDirection.lean](CrossDirection.lean) verifies the sign given the residues, the two-coordinate square and the scalar boundary steps. The spectral and graph arguments are on paper. |

Further theorem and equation numbers below refer to the technical companion unless explicitly attributed to the article.

## Applying the local test

Let the two marks be disjoint edges $e$ and $f=ab$. For Theorem 9.4, delete $a,b$ and all their incident edges, keeping $e$. Find the block $X$ containing $e$, with a bridge counted as a block. Remove $e$ from $X$, discard loops and merge parallel edges. If every remaining edge belongs to at most one simple cycle, the exact sign holds at all nonnegative weights. Every other block can be arbitrary. Either mark may be used first.

For example, take a chain of cycles meeting at cut vertices, join its ends by $e$, and connect $a,b$ to the chain in any way. The test allows any number of cycles, of any lengths.

**The multiplicative weight test** uses the same block $X$. Suppose its edge weights satisfy $w_{jk}=u_j u_k$ except at $e$, where the activity is free. All equal internal activities are allowed. The attachments to $a,b$ and all the other blocks are unrestricted. If $X$ is the entire interior and all $u_j$ and both tested activities are positive, the covariance is strictly negative exactly when $w_{aj}w_{bk}>0$ for some distinct $j,k$.

**The parallel-path test** uses the same block. If $e=LR$ and $X-e$ is a union of internally vertex-disjoint paths joining $L$ to $R$, Theorem 10.1 applies with arbitrary nonnegative weights. It allows a theta graph with three such paths, or any larger number, without a common attachment ratio. For a graph consisting only of the paths, $e$, the two terminals and their incident edges, assume the path and marked activities are positive. The inequality is strict precisely when some positive edges $ai,bj$ have $i\ne j$.

For instance, join $L,R,a,b$ to each of three vertices and add $LR,ab$. In either deletion order the remaining interior is a theta graph. When the six edges from $L,R$ have weight one, Proposition 10.3 gives a three-square decomposition with a 66-term nonnegative remainder.

**Crossed paths.** Suppose deleting $a,b,e$ leaves three internally disjoint paths between $L$ and $R$, with $e=vi$ joining internal vertices on different paths. Theorem 15.7 gives the sign for arbitrary weights and splits when $v,i$ are both adjacent to $L$. Their distances from $R$ and the length of the third path are arbitrary. Corollary 15.9 only needs $v$ adjacent to $L$ if the attachment fractions at $v$ and strictly between $L$ and $i$ coincide. Corollary 15.5 allows all lengths when the attachment fractions from $a$ are constant outside $v,i$ and the two path neighbours of $v$. With unrestricted lengths and fractions, the scalar test in equation (104) remains open. The negative values in Sections 10.6 and 15.1 concern auxiliary estimates.

**A topology-independent test.** For $e=vi$ and $f=ab$, remove $e$ and identify $a,b$, discarding loops. Combine copies of the two marked edges before applying the test. Let $q$ be the probability that $v,i$ are disconnected in this graph. Let $\sigma_v$ be the total weight from $v$ to vertices other than $i,a,b$ in the original graph. The sign holds when $(1+\sigma_v)q\le 1$. Either endpoint and either order of the marks may be used.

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

- [Mixture.lean](Mixture.lean) proves the equivalence in the homogeneous edge model. [IntegerCriterion.lean](IntegerCriterion.lean) proves that any failing integer-weight graph yields a strict violation on a smaller instance. The technical companion explains how to pass from integer weights to real weights.
- [CrossSquare.lean](CrossSquare.lean) computes a graph family with $b=2-2k^2$ and $b^2<4ac$ for every integer $k\ge2$. A coefficientwise proof would fail already on this family.
- The abstract vectors $(28,12,12,5)$ and $(15,4,4,1)$ pass the six endpoint inequalities and give a negative value at $t=1$. The proof must use more information about the common graph. These vectors carry no claim of graph realizability.
- [Pinned.lean](Pinned.lean) supplies a second route via a two-by-two derivative matrix. Its general sufficient condition remains unproved.

There is also a single-direction formulation. For $f=ab$ and $e=ij$, at zero marked activities let $v_i,v_j$ denote the probabilities of connection to $a$. Put $q=v_j e_i-v_i e_j$. Equation (16) identifies $q^{\mathsf T}D_b q$ with $2v_i v_j$ times the derivative of the connection probability between $i$ and $j$ in the activity of $f$. For positive connection masses, this is an **equivalence**. Positive approximations handle vanishing masses in the universal question.

### The remaining matrix comparison

Proposition 15.2, equation (99), gives an equivalent target after deleting one endpoint. At the real shift determined by the root of the partition function, the input direction has a decomposition

$$
W=W_+-s(1-c)e_i e_i^{\mathsf T},\qquad s=1/q,\qquad c=s/(1+\sigma_v).
$$

The map $\mathcal B$ in Section 15.1 is positive. For $c<1$ the needed estimate is $\mathcal B(W_+)\succeq s(1-c)\mathcal B(e_i e_i^{\mathsf T})$ for all data in (98). Positivity of the two sides separately does not compare them. The negative input has rank one. Its image need not have rank one.

Section 17 gives an independent formulation. Write $R_G$ for the edge correction in the inverse of the extended connection matrix. For nonadjacent poles $a,b$ the full order $R_{G/ab}\succeq R_G$ is sufficient. Equation (122) shows that the original conjecture needs only the directions $e_{h_1}-e_{h_2}$ from splitting an edge into two parallel copies. The minimality conclusion of Corollary 17.7 concerns the full order.

### Testing every activity between four fixed terminals

For marks $01,23$, remove the four possible direct cross edges $02,03,12,13$ and keep everything else fixed. Theorems 20.1 and 20.3 in the companion use all six choices of two edges. Theorem 1.2 in [the article](Submission.pdf) reduces these to $\{02,13\}$ and $\{03,12\}$. For each choice insert weights $s,t$ and write

$$
AB-nu=\alpha(s)t^2+\beta(s)t+\gamma(s).
$$

The contraction bound gives $\alpha(s)\ge0$. It remains to prove $\gamma(s)\ge0$ for $s\ge0$ and $4\alpha(s)\gamma(s)-\beta(s)^2\ge0$ wherever $\beta(s)<0$ on this half-line. The last polynomial has degree at most two for incident edges and degree four with negative leading coefficient for disjoint edges. Each case needs at most one isolated interior minimum, as well as boundary and tail checks. **The unresolved step is to prove these tests for the tables of all interiors.** The restriction to two edges is proved for the scalar correlation problem. It does not presume the stronger matrix test below.

[DirectPairCheck.py](DirectPairCheck.py) exposes a reusable function called with a vertex count and a list of background triples with rational weights. The first four vertices are the marked endpoints. Run Python with assertions enabled. For instance, this verifies all six tests with one additional vertex.

~~~python
from DirectPairCheck import check_pairs
masses, certificates = check_pairs(5, [(0,4,1), (1,4,3), (2,4,2), (3,4,5)])
~~~

For the eight-vertex example on page 109, the interior is a complete graph with weights 1 through 6 and the attachment matrix has determinant 2102. The [log](checks/DirectPairLog.txt) records all twelve sign intervals and the comparison of the 44 integer inputs with the Lean tables. The interior and its attachments are fixed while all four direct activities and both marked activities are free.

### A sufficient determinant test

Keep all the vertices and differentiate the connection probabilities in the activity of $vi$ at zero. Let $C_{jk}$ denote these derivatives. For any other pair $jk$ it suffices to show

$$
\det C_{\{v,i,j,k\},\{v,i,j,k\}}\le 0 .
$$

The incident signs and a two-by-two Schur complement give both bounds in (144). The universal determinant bound remains unproved. The [exact counts](checks/FourResponseLog.txt) cover all choices of the background weights 0–3 on five vertices, 0–2 on six vertices and 0–1 on seven vertices, including a possible parallel copy of $jk$. The first pair is fixed as 01 and the second as 23 by relabelling.

An independent sufficient condition on the smaller graph uses (135). It requires positivity of two Schur complements on the half-line for all positive remaining marks. Each scalar direction is convex. The example in [AxisCheck.py](AxisCheck.py) has a negative initial derivative, so checking the initial value alone would require another argument.

## What Lean verifies

The conclusion of `ExactTerminal.negative` holds for **any finite list** of admissible rational pieces and any two nonnegative rational marked weights. The constructors in [Stars.lean](Stars.lean) encode single stars, aligned double stars, and three-contact tables satisfying the two inequalities in equation (11) of the manuscript. The latter inequalities are hypotheses on the local data. The star tables come from direct enumeration in [StarsEnumeration.lean](StarsEnumeration.lean). The product in [RankConvolution.lean](RankConvolution.lean) merges blocks and rejects cycles for all 225 ordered partition pairs.

[ForestReduction.lean](ForestReduction.lean) proves correctness of the forest enumeration and its four-mass reduction for arbitrary lists of naturally weighted edges. An unrestricted proof would still need the implication in Problem 8.1 or another proof of the graph sign. The audit checks the stated theorems and their axiom dependencies. It does not certify the entire manuscript.

[Direction.lean](Direction.lean) proves the exact integer identity and equivalence above on graph counts. Its theorem `ForestDirection.negative_of_expansion` derives the graph sign from a finite phase expansion with specified matching data. The construction of that expansion for cactus interiors, including the two-path minor formula and the spectral decomposition, is proved in the manuscript. No such construction for arbitrary graphs is claimed.

[ParallelForm.lean](ParallelForm.lean) verifies the elimination identities and assembly of the centered form. [Allocation.lean](Allocation.lean) checks allocation signs and totals. [Hilbert.lean](Hilbert.lean) and [ParallelBudget.lean](ParallelBudget.lean) prove the projected scalar estimate and determinant factorization. [Bridge.lean](Bridge.lean) checks a second factorization. The theorem `BundleSign.negative_of_expansion` takes the Schur and projection data, allocation conditions and a matching identity as hypotheses. Equation (65) explains the matching for a positive bundle. [ParallelCheck.py](ParallelCheck.py) compares the formula with eight graph enumerations and [BridgeCheck.py](BridgeCheck.py) checks sixteen path decompositions in six bundles.

The theorem `ThreePaths.negative` has no such hypotheses. It verifies the graph enumeration, expands the polynomial and proves nonnegativity for all six attachment weights and both marked weights in the natural numbers. The six path edges are fixed at weight one.

The theorem [FourResponse.cycle_negative](FourResponse.lean) starts with the four edges joining $\{0,1\}$ to $\{2,3\}$, with probes 01 and 23. All six weights are arbitrary natural numbers. The graph enumeration supplies all entries of the derivative matrix. The theorem FourResponse.negative on general graphs takes the four incident signs and the determinant inequality as hypotheses.

Theorem 20.1 uses the three-terminal bound and constrained optimization on paper. Lean checks the contradiction between the one-sided derivative and the fixed-total quadratic coefficient. The theorem [DirectPair.graph_iff](DirectPair.lean) takes the remaining two free edge weights in homogeneous coordinates. [EightVertices.all_six](EightVertices.lean) checks the six signs from the supplied integer tables. Python computes the tables from the graph. Passage to real activities uses continuity.

The audit builds 154 Lean files and prints the axiom dependencies of 979 distinct declarations. They use at most `propext`, `Classical.choice` and `Quot.sound`. The exact graph examples include [12 forests](ForestPinCheck.py), [14 unicyclic interiors](CycleCheck.py), [four cacti with nonzero correction](CactusCheck.py) and [two-pole and vertex-sum checks](TerminalCheck.py).

## Reproduction

The Lean audit uses Lean 4.36.0 with its standard library. The coefficient checks for Lemmas 10.7 and 11.1 and Theorem 11.3 in the layered networks article, as well as the eight- and nine-vertex expansions, use a C++17 compiler (GCC or Clang). The seven-prime calculation runs four jobs by default. Set NINE_JOBS=1 to run them sequentially. It compares the regenerated Lean data byte for byte with the checked-in module. The Lean script builds in a fresh temporary directory with `--trust=0`. Python 3.12 and SymPy 1.14 were used for the polynomial calculations.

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
python3 StarCheck.py
python3 PoleCheck.py
python3 ResidueCheck.py
python3 CliffordCheck.py
python3 LadderCheck.py
python3 RungCheck.py
python3 SubstitutionCheck.py
python3 PrecisionCheck.py
python3 ParallelRuleCheck.py
python3 SeriesRuleCheck.py
python3 LeafRuleCheck.py
python3 RailCheck.py
python3 CliqueCheck.py
python3 ResponseCheck.py
python3 EndpointCheck.py
python3 AxisCheck.py
python3 CubicPivotCheck.py
python3 LeafTransferCheck.py
python3 FourResponseCheck.py
python3 DirectEdgesCheck.py
python3 DirectPairCheck.py
python3 OppositeCheck.py
python3 MatrixOppositeCheck.py
python3 CenteredQuarticCheck.py
python3 CenteredSignCheck.py
python3 CenteredExamplesCheck.py
python3 PinDerivativeCheck.py
python3 CompositionCheck.py
python3 ZeroPhaseCheck.py
python3 SplitLaplacianCheck.py
python3 CrossDirectionCheck.py
python3 RCcheck.py
python3 HighActivityCheck.py
python3 LayerCheck.py
python3 CutCheck.py
python3 NineCheck.py
python3 TripleApplicationCheck.py
python3 FourSegmentsCheck.py
python3 -B FourSegmentsTrees.py
python3 -B EnergyCheck.py
python3 -B LinkCheck.py
python3 -B BoundaryCheck.py
python3 -B TwoStarCheck.py
python3 -B LorentzCheck.py
python3 -B ContactConeCheck.py
python3 FourCapCheck.py
python3 ShiftCheck.py
python3 ShiftTablesCheck.py
c++ -std=c++17 -O3 BalancedArm.cpp -o /tmp/BalancedArm
/tmp/BalancedArm
c++ -std=c++17 -O3 ArmReduction.cpp -o /tmp/ArmReduction
/tmp/ArmReduction
c++ -std=c++17 -O3 HarmonicTriple.cpp -o /tmp/HarmonicTriple
/tmp/HarmonicTriple /tmp/HarmonicTriple.txt
python3 HarmonicTripleCheck.py /tmp/HarmonicTriple.txt
python3 EightCyclesCheck.py /tmp/HarmonicTriple.txt
c++ -std=c++17 -O3 -DINCIDENT HarmonicTriple.cpp -o /tmp/IncidentEight
/tmp/IncidentEight
python3 WagnerGramCheck.py
python3 NineLiftCheck.py /tmp/NineLift.txt
c++ -std=c++17 -O3 NineRemainder.cpp -o /tmp/NineRemainder
/tmp/NineRemainder /tmp/NineLift.txt
python3 NineBlocks.py
python3 NineCharges.py
python3 -B NinePositiveCheck.py
python3 OutsideCheck.py
pdflatex -halt-on-error Eight.tex
pdflatex -halt-on-error Eight.tex
pdflatex -halt-on-error HighFugacity.tex
pdflatex -halt-on-error HighFugacity.tex
pdflatex -halt-on-error Submission.tex
pdflatex -halt-on-error Submission.tex
pdflatex -halt-on-error ForestCorrelations.tex
pdflatex -halt-on-error ForestCorrelations.tex
```

[Verification logs](checks/) include the Lean audit and outputs from the Python and C++ checks listed above. No numerical optimizer or graph sample is used in the interval covering proof.

## Related documents

- [Correlations_forets.pdf](Correlations_forets.pdf) · [French source](Correlations_forets.tex). Earlier research note with the original restricted matrix example. Its description of Lean coverage predates the expanded development.
- [RCproof.pdf](RCproof.pdf) · [English source](RCproof.tex). Separate note on wheels, excluded minors and the random-cluster model. See also [Bado on uniform wheel forests](https://doi.org/10.1016/j.spl.2026.110960) and [Soga on weighted wheels](https://github.com/OpenRSI-Foundation/physics-commons/issues/150).
- The technical companion cites [the matrix method](https://hexagonmath.org/2612.02026v1), Schubr’s [three-terminal inequality](https://doi.org/10.5281/zenodo.25313022) and [rank-one replacement](https://doi.org/10.5281/zenodo.25314130), [Chen’s covered pairs](https://github.com/OpenRSI-Foundation/physics-commons/issues/782) and [Titov’s gluing method](https://github.com/OpenRSI-Foundation/physics-commons/issues/1068).

OpenAI Codex assisted with mathematical exploration, literature review, writing and implementation. No priority claim is made.
