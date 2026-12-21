import SplitEnergy
import LinkReduction
import HarmonicLink
import OppositeLink
import NullStar
import TwoStar
import TwoStarFamily
import Lorentz
import LorentzCone
import BoundaryTests
import ContactCone
import FourSegmentsData
import NineCertificate
import NineContact
import NineBinaryData
import TripleApplication
import CycleDegree
import WagnerCounts
import ShiftTables
import EightCycles
import EightAssembly
import WagnerGram
import ArmReduction
import HarmonicTriple
import TripleConnection
import FirstCrossing
import ScalarCut
import TwinBoundary
import TriplePair
import ShiftedCriterion
import FourCapFamily
import FourCap
import Average
import BalancedArm
import Nine
import ContractMatching
import TerminalCap
import CutMatching
import RankOneCut
import Compression
import ProjectedContacts
import DecoratedChain
import TightPairs
import Outside
import LayerTransfer
import LayerCone
import Crossing
import ResidueBudget
import PhaseSymmetry
import Transmission
import InterfaceMove
import SharedTriangle
import PendantReduction
import Promotion
import HighActivity
import ChainLayer
import BoundaryWard
import HarmonicStep
import MomentBounds
import PinDerivative
import CenteredMoment
import PortTests
import PairGeometry
import InteriorCovariance
import MarkedTriangle
import Imbalance
import TriangleMove
import DirectRemainder
import IncidentDirect
import Opposite
import CenteredQuartic
import DirectSlope
import EightVertices
import DirectPair
import DirectEdges
import CrossDirection
import SplitLaplacian
import ZeroPhase
import Composition
import FourResponse
import LeafTransfer
import Clique
import Axis
import Rail
import DetThree
import Endpoint
import Response
import CubicPivot
import StarSplit
import MixedSides
import Rung
import ThreeSun
import Clifford
import Ladder
import Volume
import Pole
import TrianglePole
import Substitution
import Precision
import ParallelRule
import Residue
import ResidueExample
import TraceForm
import LeafRule
import SplitRange
import ThreePaths
import Obstacle
import BundleSign
import Corner
import RatioCompression
import ParallelForm
import Allocation
import Hilbert
import ParallelBudget
import Bridge
import Minors
import Energy
import SchurLift
import Phase
import TerminalEnergy
import PathExample
import Stationary
import Incident
import TwoAttachment
import CactusEnergy
import Direction
import CrossSquare
import VertexSum
import TreePinning
import Profile
import Pinned
import MatrixBarrier
import ExactTerminal
import IntegerCriterion
import Inertia
import OrientedStar

#print axioms ForestReduction.sound
#print axioms ForestReduction.complete
#print axioms ForestReduction.nodup
#print axioms ForestReduction.negative_iff_fourTerminal
#print axioms ForestReduction.negative_iff_crossingBound
#print axioms ForestReduction.approximate_of_mass_bound
#print axioms ForestReduction.third_edge_obstruction
#print axioms SymmetricProbe.all_symmetric_tests
#print axioms ForestMixture.Masses.mix_iff
#print axioms ForestMixture.all_nonnegative_iff_critical
#print axioms ForestMixture.integer_obstruction
#print axioms ForestMixture.negative_of_smaller_integer_tests
#print axioms ForestInertia.positive_definite_of_negative
#print axioms ForestInertia.mixed_of_transverse_kernel
#print axioms OrientedStar.existence
#print axioms ForestAssembly.environment_nonneg
#print axioms ForestAssembly.determinant_bound
#print axioms ForestGluing.RankConvolution.convolve_eq_join
#print axioms ForestStars.Piece.determinant
#print axioms ForestStars.Enumeration.table_eq
#print axioms ExactTerminal.negative
#print axioms ForestPinned.connection_identity
#print axioms ForestPinned.negative_iff_connection
#print axioms ForestPinned.incident_iff
#print axioms ForestPinned.connection_diagonal
#print axioms ForestPinned.E_diagonal
#print axioms ForestPinned.slack_identity
#print axioms ForestPinned.pinned_obstruction
#print axioms ForestPinned.negative_minor_of_failure
#print axioms ForestPinned.negative_of_one_sided
#print axioms ForestPinned.negative_of_pinned_minor
#print axioms ForestPinned.negative_of_incident_and_pinned
#print axioms ForestPinned.negative_iff_with_slack
#print axioms MatrixBarrier.contrast_positive
#print axioms MatrixBarrier.square_identity
#print axioms MatrixBarrier.margin
#print axioms MatrixBarrier.violates_target
#print axioms Proportional.profile_estimate
#print axioms Proportional.profile_rayleigh
#print axioms Proportional.shifted_weight
#print axioms Proportional.Jet.split_identity
#print axioms Proportional.Jet.shifted_identity
#print axioms Proportional.centered_identity
#print axioms Proportional.Data.score_identity
#print axioms Proportional.aggregate
#print axioms TreePinning.branch_identity
#print axioms TreePinning.branch_tangent
#print axioms TreePinning.weighted_cauchy
#print axioms TreePinning.root_identity
#print axioms TreePinning.combine_good
#print axioms TreePinning.tree_sign
#print axioms VertexSum.jump
#print axioms VertexSum.combine
#print axioms ForestMixture.conditional_signs_are_insufficient
#print axioms CrossSquare.tables
#print axioms CrossSquare.coefficients
#print axioms CrossSquare.critical

#print axioms ForestMixture.Faces.cut_comm
#print axioms ForestMixture.Faces.evaluated
#print axioms ForestMixture.Faces.strict_faces
#print axioms ForestMixture.Faces.strict_middles
#print axioms ForestMixture.six_face_obstruction
#print axioms ForestMixture.negative_of_strict_tests
#print axioms ForestEnergy.pair_identity
#print axioms ForestEnergy.frobenius_identity
#print axioms ForestEnergy.frobenius
#print axioms ForestEnergy.dot_cauchy
#print axioms ForestEnergy.total_cost
#print axioms ForestEnergy.minimum
#print axioms ForestEnergy.comparison
#print axioms ForestEnergy.path_minor
#print axioms ForestEnergy.dual_cost
#print axioms ForestEnergy.kinetic
#print axioms ForestEnergy.direct_comparison
#print axioms ForestEnergy.shift_identity
#print axioms ForestEnergy.lift_identity
#print axioms ForestEnergy.root_lift
#print axioms ForestEnergy.directional_lift
#print axioms ForestEnergy.directional
#print axioms ForestPhase.path_minor
#print axioms ForestPhase.trace_gap
#print axioms ForestPhase.trace_bound
#print axioms CactusEnergy.parseval
#print axioms CactusEnergy.correction_eq
#print axioms CactusEnergy.correction_nonneg
#print axioms ForestPhase.three_vectors
#print axioms ForestPhase.theta_obstruction
#print axioms IncidentPin.identity
#print axioms IncidentPin.nonneg
#print axioms TwoAttachment.choose_weight
#print axioms TwoAttachment.realization
#print axioms ForestDirection.identity
#print axioms ForestDirection.negative_iff_test
#print axioms ForestDirection.sample_nonneg
#print axioms ForestDirection.negative_of_expansion
#print axioms ForestStationary.entry_bounds
#print axioms ForestStationary.aggregate
#print axioms ForestStationary.estimate
#print axioms ForestStationary.threshold
#print axioms ForestStationary.ratio_numerical
#print axioms TerminalEnergy.two_spokes
#print axioms TerminalEnergy.one_spoke
#print axioms TerminalEnergy.leading
#print axioms TerminalEnergy.laplacian
#print axioms TerminalEnergy.variance
#print axioms TerminalEnergy.interior
#print axioms TerminalEnergy.pendant_cost
#print axioms TerminalEnergy.pendant_sign
#print axioms TerminalEnergy.path_masses
#print axioms TerminalEnergy.path_identity
#print axioms TerminalEnergy.path_signs
#print axioms ForestStationary.corner_moments
#print axioms ForestStationary.corner_det
#print axioms ForestStationary.corner_estimate
#print axioms ForestStationary.corner_threshold
#print axioms ForestStationary.excess_parameter
#print axioms ForestStationary.corner_bound
#print axioms ForestStationary.star_degree
#print axioms RatioCompression.energy_identity
#print axioms RatioCompression.energy_sign
#print axioms ParallelForm.extra_edge
#print axioms ParallelForm.weighted_defect
#print axioms ParallelForm.three_terminal
#print axioms ParallelForm.mean_coefficients
#print axioms ParallelForm.quotient_cross
#print axioms ParallelForm.center
#print axioms ParallelForm.path_sign
#print axioms ParallelForm.collect_mixed
#print axioms ParallelForm.path_products
#print axioms ParallelForm.dd_entry
#print axioms ParallelForm.dd_diagonal
#print axioms ParallelForm.centered_form
#print axioms ParallelForm.path_square
#print axioms ParallelForm.assembled
#print axioms BranchAllocation.allocation_identities
#print axioms BranchAllocation.budget_identity
#print axioms BranchAllocation.allocation_signs
#print axioms BranchAllocation.sum_cost
#print axioms BranchAllocation.total_budget
#print axioms PathHilbert.cleared
#print axioms PathHilbert.square
#print axioms PathHilbert.sign
#print axioms PathHilbert.bound
#print axioms PathHilbert.path_cost
#print axioms BranchBridge.kernel_identity
#print axioms BranchBridge.rank_identity
#print axioms BranchBridge.trace_identity
#print axioms BranchBridge.budget_identity
#print axioms BranchBridge.baseline
#print axioms BranchBridge.budget_positive
#print axioms ParallelBudget.budget_identity
#print axioms ParallelBudget.path_slack
#print axioms ParallelBudget.base_det
#print axioms ParallelBudget.comparison
#print axioms ParallelBudget.sum_bound
#print axioms PathObstacle.counts
#print axioms PathObstacle.failure
#print axioms BundleSign.path_bound
#print axioms BundleSign.direction_nonneg
#print axioms BundleSign.negative_of_expansion
#print axioms ThreePaths.enumeration
#print axioms ThreePaths.expansion
#print axioms ThreePaths.negative

#print axioms StarSplit.pair_weight
#print axioms StarSplit.pairs_sum
#print axioms StarSplit.component_sum
#print axioms StarSplit.response
#print axioms StarSplit.diagonal
#print axioms StarSplit.radial
#print axioms StarSplit.extrapolate
#print axioms StarSplit.scale_order
#print axioms MixedSides.star_with_direct_edge
#print axioms MixedSides.correction_nonneg
#print axioms MixedSides.identity
#print axioms MixedSides.compensation
#print axioms MixedSides.two_stages
#print axioms MixedSides.reduced_size
#print axioms MixedSides.joint_identity
#print axioms MixedSides.joint_sign
#print axioms Pole.skew_plane
#print axioms Pole.constant
#print axioms Pole.cubic
#print axioms Pole.threshold
#print axioms Pole.sign_of_cubic
#print axioms PoleTriangle.identity
#print axioms PoleTriangle.suffices_for_all
#print axioms PoleTriangle.at_minimum
#print axioms ForestSubstitution.pole_square
#print axioms ForestSubstitution.diagonal
#print axioms ForestSubstitution.path
#print axioms ForestSubstitution.averaging
#print axioms ForestSubstitution.lift
#print axioms ForestSubstitution.identity
#print axioms ForestSubstitution.nonnegative
#print axioms ForestPrecision.first_edge
#print axioms ForestPrecision.vertex_row
#print axioms ForestPrecision.edge_row
#print axioms ForestPrecision.diagonal_row
#print axioms ForestPrecision.projection
#print axioms ForestPrecision.cancellation
#print axioms ForestPrecision.residual
#print axioms ForestPrecision.reverse_residual
#print axioms ForestPrecision.order_iff
#print axioms ForestPrecision.direction_iff
#print axioms ForestParallel.split_variance
#print axioms ForestParallel.split_dual
#print axioms ForestParallel.split_diagonal
#print axioms ForestParallel.parallel_identity
#print axioms ForestParallel.parallel_iff
#print axioms Residue.identity
#print axioms Residue.defect
#print axioms Residue.coefficient
#print axioms Residue.direction
#print axioms Residue.adjacent
#print axioms Residue.sign
#print axioms ForestLeaf.shift
#print axioms ForestLeaf.pullback
#print axioms TraceForm.diagonal
#print axioms TraceForm.determinant
#print axioms TraceForm.off_diagonal
#print axioms TraceForm.imaginary_nonneg
#print axioms ForestRung.compression
#print axioms ForestRung.scalar
#print axioms ForestRung.eigenbasis
#print axioms ResidueExample.counts
#print axioms ResidueExample.obstruction
#print axioms ForestThreeSun.reorder
#print axioms ForestThreeSun.zero_symmetric_part
#print axioms ForestThreeSun.obstruction
#print axioms ForestClifford.four_trace
#print axioms ForestClifford.entry
#print axioms ForestClifford.strong_pin
#print axioms ForestClifford.negative_of_resolvent
#print axioms ForestLadder.series
#print axioms ForestLadder.parallel
#print axioms ForestLadder.endpoint
#print axioms ForestLadder.prefixes
#print axioms CliffordVolume.outer_cycle
#print axioms CliffordVolume.volume_identity
#print axioms CliffordVolume.strict
#print axioms SplitRange.interval_identity
#print axioms SplitRange.interval_lower
#print axioms SplitRange.normalized_failure

#print axioms Clique.last_gap
#print axioms Clique.last_pos
#print axioms Clique.normalize
#print axioms Clique.omissions
#print axioms Clique.lower
#print axioms Axis.determinant
#print axioms Axis.remainder
#print axioms Axis.quotient
#print axioms Axis.tangent
#print axioms Axis.certificate
#print axioms ForestRail.cancel_odd
#print axioms ForestRail.compression
#print axioms ForestRail.insertion
#print axioms ForestRail.cut_hessian
#print axioms ForestRail.trace_sum
#print axioms DetThree.turn
#print axioms DetThree.recombine
#print axioms DetThree.completion
#print axioms DetThree.sign
#print axioms Endpoint.root
#print axioms Endpoint.line
#print axioms Endpoint.direction
#print axioms Endpoint.columns
#print axioms Endpoint.rank_bound
#print axioms Endpoint.block
#print axioms Endpoint.cost
#print axioms Endpoint.transport
#print axioms Endpoint.diagonal_slack
#print axioms Endpoint.improved_cost
#print axioms Response.orthogonal
#print axioms Response.spoke
#print axioms Response.diagonal
#print axioms Response.strict_total
#print axioms Response.corrected
#print axioms Response.curvature
#print axioms Response.residue
#print axioms ForestCubicPivot.pivot
#print axioms ForestCubicPivot.translate
#print axioms ForestCubicPivot.diagonal
#print axioms ForestCubicPivot.volume
#print axioms ForestCubicPivot.coefficient
#print axioms ForestCubicPivot.chain_bound
#print axioms ForestCubicPivot.discriminant
#print axioms ForestLeafTransfer.star
#print axioms ForestLeafTransfer.collect
#print axioms ForestLeafTransfer.shift
#print axioms ForestLeafTransfer.margin
#print axioms ForestLeafTransfer.discriminant
#print axioms ForestLeafTransfer.residual
#print axioms ForestLeafTransfer.transfer
#print axioms FourResponse.expand
#print axioms FourResponse.minor
#print axioms FourResponse.ends
#print axioms FourResponse.strict
#print axioms FourResponse.negative
#print axioms FourResponse.cycle_identity
#print axioms FourResponse.cycle_negative

#print axioms Composition.pole
#print axioms Composition.parallel_cross
#print axioms Composition.parallel_variance
#print axioms Composition.series_side
#print axioms Composition.series_cross
#print axioms Composition.sphere

#print axioms ForestZeroPhase.gram
#print axioms ForestZeroPhase.attachment
#print axioms ForestZeroPhase.projection
#print axioms ForestZeroPhase.determinant
#print axioms ForestZeroPhase.wedge

#print axioms SplitLaplacian.response
#print axioms SplitLaplacian.centered
#print axioms SplitLaplacian.shifted_row
#print axioms SplitLaplacian.split_sum
#print axioms SplitLaplacian.reconstruction
#print axioms SplitLaplacian.split_nonneg
#print axioms SplitLaplacian.pin_nonneg
#print axioms SplitLaplacian.response_lower

#print axioms CrossDirection.row
#print axioms CrossDirection.discriminant
#print axioms CrossDirection.complete_square
#print axioms CrossDirection.direction
#print axioms CrossDirection.singleton
#print axioms CrossDirection.radial
#print axioms CrossDirection.lower_endpoint
#print axioms CrossDirection.residue_sign

#print axioms DirectEdges.corner
#print axioms DirectEdges.margin
#print axioms DirectEdges.contraction
#print axioms DirectEdges.line
#print axioms DirectEdges.mass_line
#print axioms DirectEdges.product_bound
#print axioms DirectEdges.no_three

#print axioms DirectPair.Table.mixed
#print axioms DirectPair.Table.expand
#print axioms DirectPair.Table.iff_test
#print axioms DirectPair.count
#print axioms DirectPair.graph_iff
#print axioms DirectPair.negative

#print axioms EightVertices.test_xy
#print axioms EightVertices.test_xz
#print axioms EightVertices.test_xw
#print axioms EightVertices.test_yz
#print axioms EightVertices.test_yw
#print axioms EightVertices.test_zw
#print axioms EightVertices.all_six

#print axioms IncidentDirect.contraction
#print axioms IncidentDirect.energy
#print axioms IncidentDirect.affine
#print axioms IncidentDirect.delta
#print axioms IncidentDirect.shrink
#print axioms IncidentDirect.energy_sign
#print axioms IncidentDirect.decrease
#print axioms IncidentDirect.denominator
#print axioms IncidentDirect.ratio
#print axioms Opposite.counts
#print axioms Opposite.correction
#print axioms Opposite.five
#print axioms Opposite.bound
#print axioms Opposite.witness
#print axioms ForestCenteredQuartic.centered
#print axioms ForestCenteredQuartic.first_difference
#print axioms ForestCenteredQuartic.repeated_node
#print axioms ForestCenteredQuartic.second_difference
#print axioms ForestCenteredQuartic.third_difference
#print axioms ForestCenteredQuartic.recover
#print axioms ForestCenteredQuartic.obstruction
#print axioms ForestDirectSlope.counts
#print axioms ForestDirectSlope.negative
#print axioms ForestDirectSlope.square
#print axioms DirectRemainder.determinant
#print axioms DirectRemainder.shrink_phi
#print axioms DirectRemainder.axis
#print axioms DirectRemainder.interpolation
#print axioms DirectRemainder.incident
#print axioms DirectRemainder.opposite
#print axioms DirectRemainder.half_line
#print axioms Imbalance.coefficients
#print axioms Imbalance.stationary
#print axioms Imbalance.gap_identity
#print axioms Imbalance.hessian
#print axioms Imbalance.gap
#print axioms Imbalance.gradient_bound
#print axioms Imbalance.order
#print axioms Imbalance.small_baseline
#print axioms Imbalance.defect_spread
#print axioms Imbalance.imbalance
#print axioms TriangleMove.increment
#print axioms TriangleMove.split
#print axioms TriangleMove.direction
#print axioms TriangleMove.second
#print axioms TriangleMove.curvature
#print axioms TriangleMove.nonzero
#print axioms TriangleMove.star
#print axioms TriangleMove.improve
#print axioms MarkedTriangle.derivative
#print axioms MarkedTriangle.scale
#print axioms MarkedTriangle.difference
#print axioms MarkedTriangle.obstruction
#print axioms MarkedTriangle.signs
#print axioms InteriorCovariance.ordering
#print axioms InteriorCovariance.common
#print axioms InteriorCovariance.orientation
#print axioms InteriorCovariance.minors
#print axioms InteriorCovariance.center
#print axioms InteriorCovariance.rayleigh
#print axioms InteriorCovariance.variance
#print axioms InteriorCovariance.exclusion
#print axioms InteriorCovariance.nested
#print axioms PairGeometry.single
#print axioms PairGeometry.hessian
#print axioms PairGeometry.distance
#print axioms PairGeometry.lower
#print axioms PairGeometry.equalize
#print axioms PairGeometry.step
#print axioms PairGeometry.separation
#print axioms PortTests.mix_triple
#print axioms PortTests.mix_pairing
#print axioms PortTests.cone
#print axioms PortTests.two_ports
#print axioms PortTests.quotient
#print axioms PortTests.sigma_change
#print axioms PortTests.triple_rule
#print axioms PortTests.pairing_rule
#print axioms PortTests.mixture_sign
#print axioms PortTests.cone_sign
#print axioms PortTests.two_ports_sign
#print axioms PortTests.sigma_sign
#print axioms PortTests.quotient_sign
#print axioms PortTests.drift
#print axioms PortTests.sigma_of_shifts
#print axioms CenteredMoment.expansion
#print axioms CenteredMoment.additive
#print axioms CenteredMoment.product_rule
#print axioms CenteredMoment.two_vertices
#print axioms CenteredMoment.moment_sign
#print axioms CenteredMoment.variance_derivative
#print axioms CenteredMoment.component
#print axioms CenteredMoment.obstruction
#print axioms ForestPinDerivative.center
#print axioms ForestPinDerivative.pin_difference
#print axioms ForestPinDerivative.gap
#print axioms ForestPinDerivative.invariant
#print axioms MomentBounds.coefficient_shift
#print axioms MomentBounds.determinant_shift
#print axioms MomentBounds.dilution
#print axioms MomentBounds.derivative_example
#print axioms MomentBounds.determinant_example
#print axioms MomentBounds.discriminant
#print axioms MomentBounds.component_sign

#print axioms HarmonicStep.inverse_minor
#print axioms HarmonicStep.common_row
#print axioms HarmonicStep.divergence
#print axioms HarmonicStep.edge_square
#print axioms HarmonicStep.sum_square
#print axioms HarmonicStep.complete
#print axioms HarmonicStep.propagate
#print axioms HarmonicStep.positive_cost
#print axioms HarmonicStep.total_nonneg
#print axioms HarmonicStep.semidefinite
#print axioms HarmonicStep.kernel

#print axioms BoundaryWard.pullback
#print axioms BoundaryWard.block_ward
#print axioms BoundaryWard.linear
#print axioms BoundaryWard.zero_fugacity
#print axioms BoundaryWard.quotient

#print axioms ChainLayer.product
#print axioms ChainLayer.four_cycle
#print axioms ChainLayer.equal_weights
#print axioms ChainLayer.rank_one
#print axioms ChainLayer.positive
#print axioms ChainLayer.counts

#print axioms HighActivity.leading_zeros
#print axioms HighActivity.covariance_identity
#print axioms HighActivity.positive_power
#print axioms HighActivity.strict_covariance
#print axioms HighActivity.loss_nonneg
#print axioms HighActivity.tail_bound
#print axioms HighActivity.radius
#print axioms HighActivity.positive_near_zero
#print axioms HighActivity.reciprocal
#print axioms HighActivity.high_activity
#print axioms HighActivity.four_masses

#print axioms Promotion.cycle
#print axioms Promotion.forget
#print axioms Promotion.cross_term
#print axioms Promotion.centered
#print axioms Promotion.round_energy
#print axioms Promotion.round_loss
#print axioms Promotion.binary_loss
#print axioms Promotion.radial
#print axioms Promotion.cut_bound
#print axioms Promotion.promoted
#print axioms Promotion.edge_count

#print axioms PendantReduction.triple_add
#print axioms PendantReduction.pairing_add
#print axioms PendantReduction.leaf
#print axioms PendantReduction.replace
#print axioms PendantReduction.derivative
#print axioms PendantReduction.budget
#print axioms PendantReduction.degrees
#print axioms PendantReduction.bridge
#print axioms PendantReduction.bridge_square
#print axioms PendantReduction.transfer
#print axioms PendantReduction.bridge_sign

#print axioms SharedTriangle.binary_value
#print axioms SharedTriangle.single_edge
#print axioms SharedTriangle.centered
#print axioms SharedTriangle.polarization
#print axioms SharedTriangle.numerator
#print axioms SharedTriangle.difference
#print axioms SharedTriangle.descent

#print axioms InterfaceMove.affine
#print axioms InterfaceMove.level
#print axioms InterfaceMove.difference
#print axioms InterfaceMove.endpoint
#print axioms InterfaceMove.compare
#print axioms InterfaceMove.better_limit

#print axioms Transmission.step
#print axioms Transmission.detect
#print axioms Transmission.count
#print axioms Transmission.bounds

#print axioms PhaseSymmetry.cofactor
#print axioms PhaseSymmetry.diagonal_endpoint
#print axioms PhaseSymmetry.row_identity
#print axioms PhaseSymmetry.factor_pos
#print axioms PhaseSymmetry.expansion

#print axioms ResidueBudget.imaginary_nonneg
#print axioms ResidueBudget.monotone
#print axioms ResidueBudget.imaginary_of_bound
#print axioms ResidueBudget.two_positive

#print axioms Crossing.formula0
#print axioms Crossing.formula3
#print axioms Crossing.formula9
#print axioms Crossing.formula12
#print axioms Crossing.nonnegative0
#print axioms Crossing.nonnegative3
#print axioms Crossing.nonnegative9
#print axioms Crossing.nonnegative12

#print axioms LayerCone.twice_X
#print axioms LayerCone.C_other
#print axioms LayerCone.insert_A_same
#print axioms LayerCone.insert_A_other
#print axioms LayerCone.insert_B_first
#print axioms LayerCone.insert_B_second
#print axioms LayerCone.insert_B_other
#print axioms LayerCone.insert_X
#print axioms LayerCone.insert_C
#print axioms LayerCone.insert_D
#print axioms LayerCone.X_mem
#print axioms LayerCone.invariant
#print axioms LayerCone.terminal
#print axioms LayerCone.pairing_B
#print axioms LayerCone.pairing_C
#print axioms LayerCone.pairing_D
#print axioms LayerCone.antisymm
#print axioms LayerCone.compound_A
#print axioms LayerCone.compound_B
#print axioms LayerCone.compound_C
#print axioms LayerCone.compound_D
#print axioms LayerCone.compound_nonpos
#print axioms LayerCone.terminal_list

#print axioms LayerTransfer.minors_A
#print axioms LayerTransfer.minors_B
#print axioms LayerTransfer.minors_C
#print axioms LayerTransfer.minors_D
#print axioms LayerTransfer.swap12
#print axioms LayerTransfer.swap23
#print axioms LayerTransfer.cyclic
#print axioms LayerTransfer.cyclic'
#print axioms LayerTransfer.swap13
#print axioms LayerTransfer.positive_A
#print axioms LayerTransfer.positive_B
#print axioms LayerTransfer.positive_C
#print axioms LayerTransfer.positive_D
#print axioms LayerTransfer.positive_minors
#print axioms LayerTransfer.expansion
#print axioms LayerTransfer.image_eq
#print axioms LayerTransfer.E_mem
#print axioms LayerTransfer.weighted_mem
#print axioms LayerTransfer.image_mem
#print axioms LayerTransfer.crossing_mem
#print axioms LayerTransfer.op_mem
#print axioms LayerTransfer.run_mem
#print axioms LayerTransfer.table_sign
#print axioms LayerTransfer.chain_sign
#print axioms LayerTransfer.row_expansion
#print axioms LayerTransfer.row_good
#print axioms LayerTransfer.op_good
#print axioms LayerTransfer.run_good
#print axioms LayerTransfer.total_positive
#print axioms LayerTransfer.probabilities

#print axioms Outside.marked_path
#print axioms Outside.states
#print axioms Outside.choices
#print axioms Outside.tail
#print axioms Outside.product_test
#print axioms Outside.outside_bound
#print axioms Outside.cycle_bound
#print axioms Outside.grouped_sign

#print axioms TightPairs.probe_polynomial
#print axioms TightPairs.first_step
#print axioms TightPairs.contrast
#print axioms TightPairs.rearrange
#print axioms TightPairs.first_row
#print axioms TightPairs.row_sign
#print axioms TightPairs.tight_neighbor
#print axioms TightPairs.separation
#print axioms TightPairs.three_rows
#print axioms TightPairs.three_sign
#print axioms TightPairs.strict_copy
#print axioms TightPairs.tight_rows
#print axioms TightPairs.weighted_bound

#print axioms DecoratedChain.table_A
#print axioms DecoratedChain.table_B
#print axioms DecoratedChain.table_C
#print axioms DecoratedChain.table_D
#print axioms DecoratedChain.table_G
#print axioms DecoratedChain.G_formula
#print axioms DecoratedChain.image_G
#print axioms DecoratedChain.G_nonnegative
#print axioms DecoratedChain.positive_G
#print axioms DecoratedChain.decorated
#print axioms DecoratedChain.transfer
#print axioms DecoratedChain.terminal_sign
#print axioms DecoratedChain.chain_invariant
#print axioms DecoratedChain.rayleigh
#print axioms DecoratedChain.edge_sign

#print axioms ProjectedContacts.zero_root
#print axioms ProjectedContacts.branch_update
#print axioms ProjectedContacts.lift
#print axioms ProjectedContacts.imag_zero
#print axioms ProjectedContacts.diagonal_reality
#print axioms ProjectedContacts.ratio
#print axioms ProjectedContacts.minor
#print axioms ProjectedContacts.diagonal

#print axioms Compression.pair_square
#print axioms Compression.objective
#print axioms Compression.inverse
#print axioms Compression.coefficient
#print axioms Compression.minimum
#print axioms Compression.schur
#print axioms Compression.trace
#print axioms Compression.assemble

#print axioms RankOneCut.mixed
#print axioms RankOneCut.interpolate
#print axioms RankOneCut.wedge_bounds
#print axioms RankOneCut.threshold
#print axioms RankOneCut.all_scales

#print axioms CutMatching.cyclic_sum
#print axioms CutMatching.normalization
#print axioms CutMatching.certA
#print axioms CutMatching.certB
#print axioms CutMatching.cyclic_choice
#print axioms CutMatching.cut_lower
#print axioms CutMatching.compare
#print axioms CutMatching.negative_certificate
#print axioms CutMatching.match_negative
#print axioms CutMatching.cut_to_matching

#print axioms TerminalCap.defect
#print axioms TerminalCap.linear
#print axioms TerminalCap.star_direction
#print axioms TerminalCap.sign

#print axioms ContractMatching.normalization
#print axioms ContractMatching.certA
#print axioms ContractMatching.certB
#print axioms ContractMatching.cut_lower
#print axioms ContractMatching.negative_certificate
#print axioms ContractMatching.match_negative
#print axioms ContractMatching.cut_to_matching

#print axioms Nine.shifted
#print axioms Nine.pivot
#print axioms Nine.determinants
#print axioms Nine.same
#print axioms Nine.different
#print axioms Nine.join
#print axioms Nine.charge
#print axioms Nine.area_bounds
#print axioms Nine.cost_bound
#print axioms Nine.axis_mix
#print axioms Nine.glue
#print axioms Nine.split
#print axioms Nine.translate
#print axioms Nine.same_bound
#print axioms Nine.different_bound
#print axioms Nine.absorb
#print axioms Nine.join_bound
#print axioms Nine.four_terms

#print axioms BalancedArm.scale
#print axioms BalancedArm.balance
#print axioms BalancedArm.connected
#print axioms BalancedArm.certificate
#print axioms BalancedArm.neighbours
#print axioms BalancedArm.discriminant
#print axioms BalancedArm.negative
#print axioms BalancedArm.nonnegative

#print axioms Average.axis_atoms
#print axioms Average.curved_atom
#print axioms Average.mean_formula
#print axioms Average.mean_pair
#print axioms Average.mean_gain
#print axioms Average.mean_both
#print axioms Average.both_swap
#print axioms Average.both_linear
#print axioms Average.positive_mix
#print axioms Average.signed_mix
#print axioms Average.avg_const
#print axioms Average.avg_mono
#print axioms Average.both_mono
#print axioms Average.interpolate
#print axioms Average.average_left
#print axioms Average.allocation
#print axioms Average.residual
#print axioms Average.unit_gain
#print axioms Average.comparison
#print axioms Average.shared_charge
#print axioms Average.split_charge
#print axioms Average.disjoint_charge

#print axioms FourCap.signs
#print axioms FourCap.quadratic
#print axioms FourCap.comparison
#print axioms FourCap.obstruction
#print axioms FourCap.add_val
#print axioms FourCap.neg_val
#print axioms FourCap.scale_val
#print axioms FourCap.mul_val
#print axioms FourCap.val_nn
#print axioms FourCap.margin

#print axioms FourCapFamily.rates
#print axioms FourCapFamily.remainder_c
#print axioms FourCapFamily.quadratic
#print axioms FourCapFamily.comparison
#print axioms FourCapFamily.adjacent
#print axioms FourCapFamily.degree

#print axioms ArmReduction.reduction_identity
#print axioms ArmReduction.interpolation
#print axioms ArmReduction.connected_mass
#print axioms ArmReduction.neighbours
#print axioms ArmReduction.concavity
#print axioms ArmReduction.activity_bound
#print axioms ArmReduction.star
#print axioms ArmReduction.realization
#print axioms ArmReduction.residual
#print axioms HarmonicTriple.class1
#print axioms HarmonicTriple.class2
#print axioms HarmonicTriple.class3
#print axioms HarmonicTriple.class4
#print axioms HarmonicTriple.identity
#print axioms HarmonicTriple.nonneg
#print axioms TripleConnection.translation
#print axioms TripleConnection.split
#print axioms TripleConnection.squares
#print axioms TripleConnection.quadratic
#print axioms TripleConnection.charge
#print axioms TripleConnection.linear
#print axioms TripleConnection.sign
#print axioms FirstCrossing.kernel
#print axioms FirstCrossing.minors
#print axioms FirstCrossing.factors
#print axioms FirstCrossing.bounds
#print axioms FirstCrossing.count
#print axioms ScalarCut.density
#print axioms ScalarCut.variation
#print axioms ScalarCut.cancellation
#print axioms ScalarCut.center
#print axioms ScalarCut.difference
#print axioms ScalarCut.density_sign
#print axioms ScalarCut.bound
#print axioms ScalarCut.crossing
#print axioms ScalarCut.leading
#print axioms ScalarCut.centered_sign
#print axioms TwinBoundary.localize
#print axioms TwinBoundary.advance
#print axioms TwinBoundary.order
#print axioms TwinBoundary.excess
#print axioms TwinBoundary.cases_left
#print axioms TriplePair.coefficients
#print axioms TriplePair.diagonalAB
#print axioms TriplePair.diagonalC
#print axioms TriplePair.cofactor
#print axioms ShiftedCriterion.completion
#print axioms ShiftedCriterion.transfer
#print axioms ShiftedCriterion.quadratic
#print axioms ShiftedCriterion.shifted
#print axioms ShiftedCriterion.direct
#print axioms TwinBoundary.range
#print axioms TwinBoundary.frontier

#print axioms ShiftTables.upperSigns
#print axioms ShiftTables.lowerForm
#print axioms ShiftTables.lower1
#print axioms ShiftTables.lower2
#print axioms ShiftTables.lower3

#print axioms EightCycles.difference
#print axioms EightCycles.denominator
#print axioms EightCycles.squares
#print axioms EightCycles.parameters
#print axioms EightCycles.cleared_nonnegative
#print axioms EightCycles.nonnegative

#print axioms EightAssembly.expand
#print axioms EightAssembly.identity
#print axioms EightAssembly.residual_nonneg
#print axioms EightAssembly.charge
#print axioms EightAssembly.Group.nonneg
#print axioms EightAssembly.sum_nonnegative
#print axioms EightAssembly.graph_bound

#print axioms WagnerGram.forced
#print axioms WagnerGram.bound
#print axioms WagnerGram.contradiction

#print axioms WagnerCounts.catalogue
#print axioms WagnerCounts.abr
#print axioms WagnerCounts.abs
#print axioms WagnerCounts.abwxps
#print axioms WagnerCounts.bvxpqr
#print axioms WagnerCounts.auwqrs
#print axioms WagnerCounts.allEdges

#print axioms CycleDegree.add_edge
#print axioms CycleDegree.count_bound
#print axioms CycleDegree.minimum_degree
#print axioms CycleDegree.no_internal
#print axioms CycleDegree.triangle_count
#print axioms CycleDegree.classification
#print axioms CycleDegree.independent_bound
#print axioms CycleDegree.star_bound
#print axioms CycleDegree.triangle_bound
#print axioms CycleDegree.obstruction
#print axioms CycleDegree.all_orders
#print axioms CycleDegree.order_nine
#print axioms CycleDegree.transfer_current
#print axioms CycleDegree.bracket
#print axioms CycleDegree.diagonal_correction
#print axioms CycleDegree.divergence_term
#print axioms CycleDegree.current_correction
#print axioms CycleDegree.square_sum
#print axioms CycleDegree.top_cancellation

#print axioms ShiftIdentity.resplit
#print axioms ShiftIdentity.resplit_probe
#print axioms ShiftIdentity.shift
#print axioms ShiftIdentity.shift_probe
#print axioms ShiftIdentity.add_link
#print axioms ShiftIdentity.aggregate
#print axioms ShiftProbe.chain
#print axioms ShiftProbe.change
#print axioms ShiftProbe.upper_identity
#print axioms ShiftProbe.shifted_identity
#print axioms ShiftProbe.nonnegative
#print axioms ShiftProbe.upper
#print axioms ShiftProbe.shifted
#print axioms ShiftWeights.initial
#print axioms ShiftWeights.shifted_partition
#print axioms ShiftWeights.bounds
#print axioms TripleCount.eliminate_ac
#print axioms TripleCount.eliminate_bc
#print axioms TripleCount.step
#print axioms TripleCount.enumerate
#print axioms TripleCount.identity
#print axioms TripleCount.aggregate
#print axioms TripleBridge.compatible
#print axioms TripleBridge.shift
#print axioms TripleTable.compatible
#print axioms TripleTable.fixed_total
#print axioms TripleTable.linked
#print axioms TripleTable.identities
#print axioms TripleCompression.split_product
#print axioms TripleCompression.moment
#print axioms TripleCompression.direction
#print axioms TripleCompression.transform
#print axioms TripleCompression.gap_identity
#print axioms TripleCompression.shift_identity
#print axioms TripleCompression.margins
#print axioms TripleCompression.absorb
#print axioms TripleCompression.compression
#print axioms TripleApplication.input
#print axioms TripleApplication.changed
#print axioms TripleApplication.positive_rows
#print axioms TripleApplication.sign

#print axioms NineBinary.length_push
#print axioms NineBinary.length_shift
#print axioms NineBinary.form_push
#print axioms NineBinary.translate
#print axioms NineBinary.form_append
#print axioms NineBinary.swap
#print axioms NineBinary.eval_nonneg
#print axioms NineBinary.ray
#print axioms NineBinary.positive
#print axioms NineContact.lift
#print axioms NineContact.second
#print axioms NineContact.polarization
#print axioms NineContact.local_bound
#print axioms NineContact.sum_bound
#print axioms NineContact.contacts
#print axioms NineBinaryData.checked
#print axioms NineBinaryData.count
#print axioms NineBinaryData.nonnegative
#print axioms NineCertificate.bounds
#print axioms NineCertificate.unique
#print axioms NineCertificate.sum_nonnegative
#print axioms NineCertificate.determinant
#print axioms NineCertificate.next_range

#print axioms FourSegments.normalized
#print axioms FourSegments.component_identity
#print axioms FourSegments.decomposition
#print axioms FourSegments.interpolate
#print axioms FourSegments.nonnegative
#print axioms FourSegments.integer_form
#print axioms FourSegments.absorb
#print axioms FourSegmentsData.checked
#print axioms FourSegmentsData.count
#print axioms FourSegmentsData.nonnegative

#print axioms SplitEnergy.zero_contact
#print axioms SplitEnergy.one_contact
#print axioms SplitEnergy.one_mean
#print axioms SplitEnergy.two_contacts
#print axioms SplitEnergy.two_mean
#print axioms SplitEnergy.derivative
#print axioms SplitEnergy.variance_step
#print axioms SplitEnergy.variance_three
#print axioms SplitEnergy.three_nonneg
#print axioms SplitEnergy.transfer
#print axioms LinkReduction.quadratic
#print axioms LinkReduction.middle
#print axioms LinkReduction.defect
#print axioms LinkReduction.energy
#print axioms LinkReduction.square_gap
#print axioms LinkReduction.nonnegative
#print axioms HarmonicLink.upper
#print axioms HarmonicLink.lower_four
#print axioms HarmonicLink.lower_three
#print axioms HarmonicLink.conditional
#print axioms OppositeLink.choice
#print axioms OppositeLink.share
#print axioms OppositeLink.sum_bound
#print axioms OppositeLink.upper
#print axioms OppositeLink.lower
#print axioms NullStar.direct
#print axioms NullStar.square
#print axioms NullStar.translated
#print axioms NullStar.star_identity
#print axioms NullStar.discriminant
#print axioms NullStar.budget
#print axioms NullStar.scalar_shift
#print axioms NullStar.slope
#print axioms NullStar.star_envelope
#print axioms NullStar.probe_bound
#print axioms NullStar.null_shift
#print axioms TwoStar.affine
#print axioms TwoStar.cubic
#print axioms TwoStar.append
#print axioms TwoStar.correction
#print axioms TwoStar.root_bound
#print axioms TwoStar.sign
#print axioms TwoStar.center
#print axioms TwoStar.clearL
#print axioms TwoStar.clearE
#print axioms TwoStar.clearF
#print axioms Lorentz.expansion
#print axioms Lorentz.translate
#print axioms Lorentz.shift
#print axioms Lorentz.product
#print axioms Lorentz.comparison
#print axioms Lorentz.squares
#print axioms Lorentz.sq
#print axioms Lorentz.reverse_cauchy
#print axioms Lorentz.applied
#print axioms BoundaryTests.increment
#print axioms BoundaryTests.correction
#print axioms BoundaryTests.promoted
#print axioms BoundaryTests.conditional
#print axioms BoundaryTests.double_split
#print axioms BoundaryTests.lower
#print axioms BoundaryTests.upper
#print axioms BoundaryTests.step
#print axioms BoundaryTests.propagate
#print axioms BoundaryTests.five
#print axioms ContactCone.count
#print axioms ContactCone.checked
#print axioms ContactCone.nonnegative
#print axioms ContactCone.mix_nonneg
#print axioms ContactCone.mixture
