#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for unit in ForestReduction Interface Assembly Gluing RankConvolution Stars StarsEnumeration ExactTerminal Mixture IntegerCriterion Inertia OrientedStar MatrixBarrier Pinned Profile TreePinning VertexSum CrossSquare Minors Energy SchurLift Phase TerminalEnergy PathExample Stationary Incident TwoAttachment CactusEnergy Direction Corner RatioCompression ParallelForm Allocation Hilbert ParallelBudget Bridge Obstacle BundleSign ThreePaths StarSplit MixedSides Rung ThreeSun Clifford Ladder Volume Pole TrianglePole Substitution Precision ParallelRule Residue ResidueExample TraceForm LeafRule SplitRange Rail DetThree Endpoint Response CubicPivot Axis Clique LeafTransfer FourResponse Composition ZeroPhase SplitLaplacian CrossDirection DirectEdges DirectPair EightVertices IncidentDirect DirectRemainder DirectSlope Opposite CenteredQuartic Imbalance TriangleMove MarkedTriangle InteriorCovariance PairGeometry PortTests CenteredMoment PinDerivative MomentBounds HarmonicStep BoundaryWard ChainLayer HighActivity Promotion PendantReduction SharedTriangle InterfaceMove Transmission PhaseSymmetry ResidueBudget Crossing LayerCone LayerTransfer Outside TightPairs DecoratedChain ProjectedContacts Compression RankOneCut CutMatching TerminalCap ContractMatching Nine BalancedArm Average FourCap FourCapFamily ArmReduction HarmonicTriple TripleConnection FirstCrossing ScalarCut TwinBoundary TriplePair ShiftedCriterion ShiftTables EightCycles EightAssembly CycleDegree WagnerCounts WagnerGram ShiftIdentity ShiftProbe ShiftWeights TripleCount TripleBridge TripleTable TripleCompression TripleApplication NineContact NineBinary NineBinaryData NineCertificate FourSegments FourSegmentsData SplitEnergy LinkReduction HarmonicLink OppositeLink NullStar TwoStar TwoStarFamily Lorentz LorentzCone BoundaryTests ContactCone Audit
do
    printf 'Checking %s.lean\n' "$unit"
    lean --trust=0 -o "$tmp/$unit.olean" "$unit.lean"
done
