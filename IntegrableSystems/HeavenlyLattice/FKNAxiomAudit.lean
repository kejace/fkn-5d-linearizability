module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKN5DDetControl
public import IntegrableSystems.HeavenlyLattice.FKNAnalyticBridge
public import IntegrableSystems.HeavenlyLattice.FKNFirstJetDifferentiation
public import IntegrableSystems.HeavenlyLattice.FKNFrameDensity
public import IntegrableSystems.HeavenlyLattice.FKNGlobalDetPair
public import IntegrableSystems.HeavenlyLattice.FKNGlobalRealNormalForms
public import IntegrableSystems.HeavenlyLattice.FKNGraphCurvature
public import IntegrableSystems.HeavenlyLattice.FKNHermitianInertia
public import IntegrableSystems.HeavenlyLattice.FKNHessianReconstruction
public import IntegrableSystems.HeavenlyLattice.FKNBoundarySymbolRank
public import IntegrableSystems.HeavenlyLattice.FKNCanonicalInertia
public import IntegrableSystems.HeavenlyLattice.FKNCayleySylvester
public import IntegrableSystems.HeavenlyLattice.FKNCoefficientRegularity
public import IntegrableSystems.HeavenlyLattice.FKNCurvatureAndDiscriminant
public import IntegrableSystems.HeavenlyLattice.FKNDetGraphRigidity
public import IntegrableSystems.HeavenlyLattice.FKNDetOrbitPair
public import IntegrableSystems.HeavenlyLattice.FKNDetPairGalois
public import IntegrableSystems.HeavenlyLattice.FKNDetZeroSetPair
public import IntegrableSystems.HeavenlyLattice.FKNEvenSignSeparation
public import IntegrableSystems.HeavenlyLattice.FKNExactDeterminants
public import IntegrableSystems.HeavenlyLattice.FKNExchangedComplexSection
public import IntegrableSystems.HeavenlyLattice.FKNExchangedPairForm
public import IntegrableSystems.HeavenlyLattice.FKNExchangedPhase
public import IntegrableSystems.HeavenlyLattice.FKNExchangedRealBasis
public import IntegrableSystems.HeavenlyLattice.FKNExplicitDetSolution
public import IntegrableSystems.HeavenlyLattice.FKNFiniteTypeUniqueness
public import IntegrableSystems.HeavenlyLattice.FKNGTCovariance
public import IntegrableSystems.HeavenlyLattice.FKNGTDerivation
public import IntegrableSystems.HeavenlyLattice.FKNGibbonsTsarev
public import IntegrableSystems.HeavenlyLattice.FKNInertiaTransport
public import IntegrableSystems.HeavenlyLattice.FKNLagrangianCharts
public import IntegrableSystems.HeavenlyLattice.FKNLagrangianChartsGlobal
public import IntegrableSystems.HeavenlyLattice.FKNMainTheorems
public import IntegrableSystems.HeavenlyLattice.FKNNullPairDichotomy
public import IntegrableSystems.HeavenlyLattice.FKNNullPairToTwoFlat
public import IntegrableSystems.HeavenlyLattice.FKNPairTypeSeparation
public import IntegrableSystems.HeavenlyLattice.FKNProlongation
public import IntegrableSystems.HeavenlyLattice.FKNRank10Certificate
public import IntegrableSystems.HeavenlyLattice.FKNRationalChartOrder
public import IntegrableSystems.HeavenlyLattice.FKNRealDescent
public import IntegrableSystems.HeavenlyLattice.FKNRealFormsObstruction
public import IntegrableSystems.HeavenlyLattice.FKNSignatureOrdering
public import IntegrableSystems.HeavenlyLattice.FKNSplitLevelNormalization
public import IntegrableSystems.HeavenlyLattice.FKNSplitRealPair
public import IntegrableSystems.HeavenlyLattice.FKNSymmetricChartOrder
public import IntegrableSystems.HeavenlyLattice.FKNTangentCurves
public import IntegrableSystems.HeavenlyLattice.FKNThirdJetObstruction
public import IntegrableSystems.HeavenlyLattice.FKNRealOrbitClassification
public import IntegrableSystems.HeavenlyLattice.FKNExplicitRealFormSolutions
public import IntegrableSystems.HeavenlyLattice.FKNSecondJetProlongation
public import IntegrableSystems.HeavenlyLattice.FKNProlongationODE
public import IntegrableSystems.HeavenlyLattice.FKNModelComparison
public import IntegrableSystems.HeavenlyLattice.FKNCayleyClassification
public import IntegrableSystems.HeavenlyLattice.FKNSingleMapContinuation

meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

public section

/-!
# Exhaustive public FKN theorem foundational audit

Every public `theorem` and `lemma` declaration in the imported FKN modules is
listed explicitly below, including helper lemmas and the older conditional
wrappers. Structure projections and definitions are not counted as theorems.
The audit covers the source declarations present in this change; additions to
those modules must add their corresponding command here.

In the table, `S` denotes `{propext, Classical.choice, Quot.sound}`. Each row
records the allowed upper bound, not a claim that every theorem uses all three.
The commands print the actual transitive dependencies during the build. A final
command checks the permitted set and fails compilation on any extra dependency,
transitively including private and generated dependencies of every listed result.

| Module | Public results | Allowed dependencies |
| --- | ---: | --- |
| `FKN5DDetControl` | 24 | ⊆ S |
| `FKNAnalyticBridge` | 24 | ⊆ S |
| `FKNBoundarySymbolRank` | 52 | ⊆ S |
| `FKNCanonicalInertia` | 16 | ⊆ S |
| `FKNCayleySylvester` | 14 | ⊆ S |
| `FKNCoefficientRegularity` | 8 | ⊆ S |
| `FKNCurvatureAndDiscriminant` | 18 | ⊆ S |
| `FKNDetGraphRigidity` | 21 | ⊆ S |
| `FKNDetOrbitPair` | 48 | ⊆ S |
| `FKNDetPairGalois` | 36 | ⊆ S |
| `FKNDetZeroSetPair` | 18 | ⊆ S |
| `FKNEvenSignSeparation` | 16 | ⊆ S |
| `FKNExactDeterminants` | 23 | ⊆ S |
| `FKNExchangedComplexSection` | 27 | ⊆ S |
| `FKNExchangedPairForm` | 32 | ⊆ S |
| `FKNExchangedPhase` | 18 | ⊆ S |
| `FKNExchangedRealBasis` | 21 | ⊆ S |
| `FKNExplicitDetSolution` | 19 | ⊆ S |
| `FKNFiniteTypeUniqueness` | 9 | ⊆ S |
| `FKNGTCovariance` | 65 | ⊆ S |
| `FKNGTDerivation` | 45 | ⊆ S |
| `FKNGibbonsTsarev` | 18 | ⊆ S |
| `FKNFirstJetDifferentiation` | 11 | ⊆ S |
| `FKNFrameDensity` | 20 | ⊆ S |
| `FKNGlobalDetPair` | 18 | ⊆ S |
| `FKNGlobalRealNormalForms` | 16 | ⊆ S |
| `FKNGraphCurvature` | 17 | ⊆ S |
| `FKNHermitianInertia` | 27 | ⊆ S |
| `FKNHessianReconstruction` | 15 | ⊆ S |
| `FKNInertiaTransport` | 13 | ⊆ S |
| `FKNLagrangianCharts` | 53 | ⊆ S |
| `FKNLagrangianChartsGlobal` | 10 | ⊆ S |
| `FKNMainTheorems` | 7 | ⊆ S |
| `FKNNullPairDichotomy` | 17 | ⊆ S |
| `FKNNullPairToTwoFlat` | 50 | ⊆ S |
| `FKNPairTypeSeparation` | 25 | ⊆ S |
| `FKNProlongation` | 8 | ⊆ S |
| `FKNRank10Certificate` | 20 | ⊆ S |
| `FKNRationalChartOrder` | 28 | ⊆ S |
| `FKNRealDescent` | 16 | ⊆ S |
| `FKNRealFormsObstruction` | 28 | ⊆ S |
| `FKNSignatureOrdering` | 33 | ⊆ S |
| `FKNSplitLevelNormalization` | 19 | ⊆ S |
| `FKNSplitRealPair` | 38 | ⊆ S |
| `FKNSymmetricChartOrder` | 25 | ⊆ S |
| `FKNTangentCurves` | 17 | ⊆ S |
| `FKNThirdJetObstruction` | 13 | ⊆ S |

This is a foundational audit (Astra B3/L7), not a proof that hypotheses
are satisfied or that a theorem has the geometric scope advertised informally.
`FKNHessianReconstruction` discharges the reconstruction step left open in
`FKNAnalyticBridge`. The geometric prolongation and orbit obligations remain. No function-count interpretation of integrability is inferred from the
definition of its complex formal GT convention.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNAxiomAudit

open IntegrableSystems.HeavenlyLattice

/-! ## FKN5DDetControl -/
#print axioms FKN5DDetControl.smaDet_eq_zero_iff
#print axioms FKN5DDetControl.smaDet_mul_adjugate
#print axioms FKN5DDetControl.smaAdjugate_mul
#print axioms FKN5DDetControl.smaSymbol_mul_distrib
#print axioms FKN5DDetControl.smaSymbol_isSymm
#print axioms FKN5DDetControl.smaSymbol_transpose_eq
#print axioms FKN5DDetControl.smaSymbol_inv_isSymm
#print axioms FKN5DDetControl.smaLegendre_isSymm
#print axioms FKN5DDetControl.smaSymbol_det
#print axioms FKN5DDetControl.smaSymbol_det_n4
#print axioms FKN5DDetControl.smaSymbol_det_n5
#print axioms FKN5DDetControl.smaSymbol_nondegenerate_n4
#print axioms FKN5DDetControl.smaSymbol_nondegenerate_n5
#print axioms FKN5DDetControl.smaSymbol_det_n4_on_sma
#print axioms FKN5DDetControl.smaSymbol_det_n5_on_sma
#print axioms FKN5DDetControl.smaSymbol_eq_smul_inv
#print axioms FKN5DDetControl.smaSymbol_eq_inv_of_detOne
#print axioms FKN5DDetControl.smaDet_conj_sl
#print axioms FKN5DDetControl.smaDet_conj_SL
#print axioms FKN5DDetControl.smaDet_conj_sl_polynomial
#print axioms FKN5DDetControl.smaSymbol_conj_sl
#print axioms FKN5DDetControl.smaDet_inv_legendre
#print axioms FKN5DDetControl.smaDet_inv_legendre_of
#print axioms FKN5DDetControl.smaDet_inv_self_dual

/-! ## FKNAnalyticBridge -/
#print axioms FKNAnalyticBridge.eval_symbolPolynomial
#print axioms FKNAnalyticBridge.eval_substitute
#print axioms FKNAnalyticBridge.substitute_symbol
#print axioms FKNAnalyticBridge.substitute_quartic
#print axioms FKNAnalyticBridge.substitute_inverse
#print axioms FKNAnalyticBridge.quartic_divisibility_congruence_iff
#print axioms FKNAnalyticBridge.nullPair_congruence_iff
#print axioms FKNAnalyticBridge.exists_symbol_factorization
#print axioms FKNAnalyticBridge.exists_symbol_normalization
#print axioms FKNAnalyticBridge.curvature_ext
#print axioms FKNAnalyticBridge.gauss_gauge
#print axioms FKNAnalyticBridge.curvature_congruence
#print axioms FKNAnalyticBridge.congr_gauge
#print axioms FKNAnalyticBridge.gauss_ricci_congruence_iff
#print axioms FKNAnalyticBridge.twoFlat_invariants
#print axioms FKNAnalyticBridge.gtFormalTest_cleared
#print axioms FKNAnalyticBridge.continuous_cleared_line
#print axioms FKNAnalyticBridge.gtFormalTest_doublePole
#print axioms FKNAnalyticBridge.gtFormalTest_nullPair
#print axioms FKNAnalyticBridge.gtFormalTest_twoFlat
#print axioms FKNAnalyticBridge.adapted_parameter_zero
#print axioms FKNAnalyticBridge.real_model_obstructions
#print axioms FKNAnalyticBridge.second_prolongation_closed
#print axioms FKNAnalyticBridge.analytic_determinant_nonflat

/-! ## FKNBoundarySymbolRank -/
#print axioms FKNBoundarySymbolRank.pencil_coeff_zero
#print axioms FKNBoundarySymbolRank.pencil_coeff_one
#print axioms FKNBoundarySymbolRank.coeff_det_one
#print axioms FKNBoundarySymbolRank.coeff_det_one_trace
#print axioms FKNBoundarySymbolRank.directionalDerivative_eq_trace
#print axioms FKNBoundarySymbolRank.directionalDerivative_swap
#print axioms FKNBoundarySymbolRank.symbol_represents
#print axioms FKNBoundarySymbolRank.adjugate_coeff_zero
#print axioms FKNBoundarySymbolRank.adjugateJet_mul
#print axioms FKNBoundarySymbolRank.adjugateJet_isSymm
#print axioms FKNBoundarySymbolRank.symbol_isSymm
#print axioms FKNBoundarySymbolRank.P_congruence
#print axioms FKNBoundarySymbolRank.twisted_isSymm
#print axioms FKNBoundarySymbolRank.pencil_eq
#print axioms FKNBoundarySymbolRank.pencil_congruence
#print axioms FKNBoundarySymbolRank.directionalDerivative_congruence
#print axioms FKNBoundarySymbolRank.symbol_congruence
#print axioms FKNBoundarySymbolRank.symbol_diagonal_entry
#print axioms FKNBoundarySymbolRank.normal_isSymm
#print axioms FKNBoundarySymbolRank.adjugate_eq_zero_of_two_zero_rows
#print axioms FKNBoundarySymbolRank.adjugateJet_eq_zero_of_three_zero_rows
#print axioms FKNBoundarySymbolRank.adjugate_normal_eq_zero
#print axioms FKNBoundarySymbolRank.adjugate_normal_singleton
#print axioms FKNBoundarySymbolRank.P_normal_singleton
#print axioms FKNBoundarySymbolRank.symbol_normal_eq_zero
#print axioms FKNBoundarySymbolRank.directionalDerivative_normal_eq_zero
#print axioms FKNBoundarySymbolRank.symbol_normal_column_zero
#print axioms FKNBoundarySymbolRank.symbol_normal_row_zero
#print axioms FKNBoundarySymbolRank.symbol_normal_singleton_pivot
#print axioms FKNBoundarySymbolRank.pivot_trace_eq_sum
#print axioms FKNBoundarySymbolRank.symbol_normal_singleton_pivot_zero
#print axioms FKNBoundarySymbolRank.adjugateJet_normal_projector
#print axioms FKNBoundarySymbolRank.symbol_normal_singleton_bottom
#print axioms FKNBoundarySymbolRank.symbol_normal_singleton_last_row
#print axioms FKNBoundarySymbolRank.symbol_normal_singleton_formula
#print axioms FKNBoundarySymbolRank.symbol_offDiagonal_entry
#print axioms FKNBoundarySymbolRank.symbol_rank_congruence
#print axioms FKNBoundarySymbolRank.rank_le_two_of_two_rows
#print axioms FKNBoundarySymbolRank.rank_le_two_of_cross
#print axioms FKNBoundarySymbolRank.boundary_symbol_rank_corank_two
#print axioms FKNBoundarySymbolRank.boundary_symbol_rank_corank_one
#print axioms FKNBoundarySymbolRank.boundary_symbol_rank_le_two
#print axioms FKNBoundarySymbolRank.boundary_symbol_not_nondegenerate
#print axioms FKNBoundarySymbolRank.boundary_symbol_rank_of_normal_form
#print axioms FKNBoundarySymbolRank.exists_congruence_normal_form
#print axioms FKNBoundarySymbolRank.boundary_symbol_rank_le_two_of_singular
#print axioms FKNBoundarySymbolRank.trailingZeros_card
#print axioms FKNBoundarySymbolRank.boundary_symbol_rank_le_two_diagonal
#print axioms FKNBoundarySymbolRank.boundary_symbol_det_eq_zero_of_singular
#print axioms FKNBoundarySymbolRank.offSection_symbol
#print axioms FKNBoundarySymbolRank.offSection_P
#print axioms FKNBoundarySymbolRank.offSection_symbol_rank

/-! ## FKNCanonicalInertia -/
#print axioms FKNCanonicalInertia.complexSign_eq_signDiagonal
#print axioms FKNCanonicalInertia.hermitianGram_positiveGraph
#print axioms FKNCanonicalInertia.hermitianGram_negativeGraph
#print axioms FKNCanonicalInertia.hermitianGram_real_scale
#print axioms FKNCanonicalInertia.graphScale_isUnit
#print axioms FKNCanonicalInertia.graphScale_scalar
#print axioms FKNCanonicalInertia.normalized_positiveGraph
#print axioms FKNCanonicalInertia.normalized_negativeGraph
#print axioms FKNCanonicalInertia.conjugate_frame_range
#print axioms FKNCanonicalInertia.exchange_of_graph_ranges
#print axioms FKNCanonicalInertia.firstFrame_normalization_of_negative_range
#print axioms FKNCanonicalInertia.exists_exchanged_incidence_presentation
#print axioms FKNCanonicalInertia.exists_canonical_presentation
#print axioms FKNCanonicalInertia.min_counts_neg_standardSigns
#print axioms FKNCanonicalInertia.canonical_inertia_unique
#print axioms FKNCanonicalInertia.canonical_inertia_unique_of_exists

/-! ## FKNCayleySylvester -/
#print axioms FKNCayleySylvester.elemSymmMinor_eq_sum
#print axioms FKNCayleySylvester.minorPoly_eval
#print axioms FKNCayleySylvester.minorPoly_natDegree
#print axioms FKNCayleySylvester.cayley_det_identity
#print axioms FKNCayleySylvester.cayleyMat_symplectic
#print axioms FKNCayleySylvester.sylvester_det_identity
#print axioms FKNCayleySylvester.basePointFree_det_reduction
#print axioms FKNCayleySylvester.elemSymmMinor_smul
#print axioms FKNCayleySylvester.elemSymmMinor_zero
#print axioms FKNCayleySylvester.elemSymmMinor_one
#print axioms FKNCayleySylvester.two_mul_elemSymmMinor_two
#print axioms FKNCayleySylvester.cayley_pullback_det
#print axioms FKNCayleySylvester.detPencil_eq
#print axioms FKNCayleySylvester.det_orbit_quadratic_at_inv

/-! ## FKNCoefficientRegularity -/
#print axioms FKNCoefficientRegularity.local_coefficient_choice
#print axioms FKNCoefficientRegularity.coefficientFamily_apply
#print axioms FKNCoefficientRegularity.samples_determine
#print axioms FKNCoefficientRegularity.coefficient_map_injective
#print axioms FKNCoefficientRegularity.hessianSamples_differentiable
#print axioms FKNCoefficientRegularity.exists_differentiable_coefficients
#print axioms FKNCoefficientRegularity.exists_normalizedData
#print axioms FKNCoefficientRegularity.thirdDerivative_of_pointwise_decomposition

/-! ## FKNCurvatureAndDiscriminant -/
#print axioms FKNCurvatureAndDiscriminant.two_mul_coordinateRiemann
#print axioms FKNCurvatureAndDiscriminant.symmetric3_cycle
#print axioms FKNCurvatureAndDiscriminant.christoffelLower_hessian
#print axioms FKNCurvatureAndDiscriminant.fourth_derivatives_cancel
#print axioms FKNCurvatureAndDiscriminant.coordinateRiemann_hessian
#print axioms FKNCurvatureAndDiscriminant.oppositeRiemann_hessian
#print axioms FKNCurvatureAndDiscriminant.coordinateRiemann_witness_0101
#print axioms FKNCurvatureAndDiscriminant.oppositeRiemann_witness_0101
#print axioms FKNCurvatureAndDiscriminant.coordinateRiemann_witness_not_ricciType
#print axioms FKNCurvatureAndDiscriminant.eq_zero_of_sq_eq_nonsquare_mul_sq
#print axioms FKNCurvatureAndDiscriminant.isSquare_of_isSquare_fractionRing
#print axioms FKNCurvatureAndDiscriminant.derivative_eval_zero_of_square
#print axioms FKNCurvatureAndDiscriminant.lineDiscriminant_not_isSquare
#print axioms FKNCurvatureAndDiscriminant.lineFrame_gram
#print axioms FKNCurvatureAndDiscriminant.frameSpecialization_discriminant
#print axioms FKNCurvatureAndDiscriminant.gramDiscriminant_not_isSquare
#print axioms FKNCurvatureAndDiscriminant.gramDiscriminant_not_isSquare_fractionRing
#print axioms FKNCurvatureAndDiscriminant.gramDiscriminant_parity

/-! ## FKNDetGraphRigidity -/
#print axioms FKNDetGraphRigidity.SeparatelyAffine.interpolate
#print axioms FKNDetGraphRigidity.SeparatelyAffine.sub
#print axioms FKNDetGraphRigidity.SeparatelyAffine.eq_zero_of_torus
#print axioms FKNDetGraphRigidity.SeparatelyAffine.ext_torus
#print axioms FKNDetGraphRigidity.separatelyAffine_product
#print axioms FKNDetGraphRigidity.bilinear_product_level
#print axioms FKNDetGraphRigidity.SeparatelyAffine.update
#print axioms FKNDetGraphRigidity.SeparatelyAffine.bilinear
#print axioms FKNDetGraphRigidity.SeparatelyAffine.zero_slice_update
#print axioms FKNDetGraphRigidity.SeparatelyAffine.zero_slice
#print axioms FKNDetGraphRigidity.separatelyAffine_product_rigidity
#print axioms FKNDetGraphRigidity.SeparatelyAffine.mul_const
#print axioms FKNDetGraphRigidity.separatelyAffine_det_pencil
#print axioms FKNDetGraphRigidity.sectionValue_right_mul
#print axioms FKNDetGraphRigidity.separatelyAffine_frame
#print axioms FKNDetGraphRigidity.separatelyAffine_congruence
#print axioms FKNDetGraphRigidity.symmetric_congruence_diagonal
#print axioms FKNDetGraphRigidity.congruence_diagonal_isSymm
#print axioms FKNDetGraphRigidity.congruence_diagonal_det
#print axioms FKNDetGraphRigidity.graphSection_eq_of_vanishing
#print axioms FKNDetGraphRigidity.graph_section_rigidity

/-! ## FKNDetOrbitPair -/
#print axioms FKNDetOrbitPair.det_stabilizes_iff
#print axioms FKNDetOrbitPair.trace_surjective
#print axioms FKNDetOrbitPair.finrank_trace_kernel
#print axioms FKNDetOrbitPair.finrank_detStabilizer
#print axioms FKNDetOrbitPair.mem_firstPlane
#print axioms FKNDetOrbitPair.mem_secondPlane
#print axioms FKNDetOrbitPair.finrank_firstPlane
#print axioms FKNDetOrbitPair.finrank_secondPlane
#print axioms FKNDetOrbitPair.firstPlane_invariant
#print axioms FKNDetOrbitPair.secondPlane_invariant
#print axioms FKNDetOrbitPair.first_coordinate_mem
#print axioms FKNDetOrbitPair.firstPlane_le_of_coordinate
#print axioms FKNDetOrbitPair.invariant_n_plane
#print axioms FKNDetOrbitPair.invariant_transverse_pair
#print axioms FKNDetOrbitPair.adjugate_eq_zero_of_rank_lt
#print axioms FKNDetOrbitPair.rank_adjugate_le_one
#print axioms FKNDetOrbitPair.rank_sub_le
#print axioms FKNDetOrbitPair.det_adjugate_ne_zero_iff
#print axioms FKNDetOrbitPair.det_adjugate_on_section
#print axioms FKNDetOrbitPair.det_directional_coeff
#print axioms FKNDetOrbitPair.pairEquation_directional_coeff
#print axioms FKNDetOrbitPair.pairEquation_line_coeff
#print axioms FKNDetOrbitPair.pairEquation_singular_both
#print axioms FKNDetOrbitPair.pairSymbol_rank_le_two
#print axioms FKNDetOrbitPair.adjugate_isUnit_iff
#print axioms FKNDetOrbitPair.singular_incidence_symbol
#print axioms FKNDetOrbitPair.frame_singular_iff
#print axioms FKNDetOrbitPair.incidenceSymbol_isSymm
#print axioms FKNDetOrbitPair.pairSymbol_isSymm
#print axioms FKNDetOrbitPair.pairSymbol_factor
#print axioms FKNDetOrbitPair.nondegenerate_pair_transverse
#print axioms FKNDetOrbitPair.pairSymbol_nondegenerate_of_transverse
#print axioms FKNDetOrbitPair.pairSymbol_nondegenerate_iff
#print axioms FKNDetOrbitPair.affineJet_coeff_zero
#print axioms FKNDetOrbitPair.affineJet_coeff_one
#print axioms FKNDetOrbitPair.affineJet_mul_coeff_one
#print axioms FKNDetOrbitPair.inverse_jet_linear_term
#print axioms FKNDetOrbitPair.fractional_action_first_order
#print axioms FKNDetOrbitPair.traceSectionJet_coeff_one
#print axioms FKNDetOrbitPair.trace_stabilizes_iff
#print axioms FKNDetOrbitPair.traceC_symm
#print axioms FKNDetOrbitPair.traceC_trace
#print axioms FKNDetOrbitPair.traceA_conformal
#print axioms FKNDetOrbitPair.traceA_add_traceC
#print axioms FKNDetOrbitPair.traceA_recover
#print axioms FKNDetOrbitPair.finrank_traceStabilizer
#print axioms FKNDetOrbitPair.stabilizer_dimension_strict
#print axioms FKNDetOrbitPair.no_stabilizer_linear_equiv

/-! ## FKNDetPairGalois -/
#print axioms FKNDetPairGalois.conjugateMatrix_involutive
#print axioms FKNDetPairGalois.conjugateMatrix_mul
#print axioms FKNDetPairGalois.conjugateSymplectic_val
#print axioms FKNDetPairGalois.conjugateSymplectic_involutive
#print axioms FKNDetPairGalois.conjugateSymplectic_mul
#print axioms FKNDetPairGalois.conjugateSymplectic_one
#print axioms FKNDetPairGalois.conjugateSymplectic_inv
#print axioms FKNDetPairGalois.conjugateFrame_involutive
#print axioms FKNDetPairGalois.conjugateFrame_action
#print axioms FKNDetPairGalois.sectionValue_conjugateFrame
#print axioms FKNDetPairGalois.conjugateFrame_lagrangian
#print axioms FKNDetPairGalois.conjugate_pullback_section
#print axioms FKNDetPairGalois.conjugateVector_involutive
#print axioms FKNDetPairGalois.conjugateVector_zero
#print axioms FKNDetPairGalois.conjugateVector_add
#print axioms FKNDetPairGalois.conjugateVector_smul
#print axioms FKNDetPairGalois.mem_conjugatePlane
#print axioms FKNDetPairGalois.conjugatePlane_involutive
#print axioms FKNDetPairGalois.conjugatePlane_coe
#print axioms FKNDetPairGalois.conjugateVector_planeAction
#print axioms FKNDetPairGalois.conjugatePlane_map
#print axioms FKNDetPairGalois.conjugatePlane_firstPlane
#print axioms FKNDetPairGalois.conjugatePlane_secondPlane
#print axioms FKNDetPairGalois.conjugatePlane_pairImage
#print axioms FKNDetPairGalois.reality_implies_proportional
#print axioms FKNDetPairGalois.reference_pair_conjugation_stable
#print axioms FKNDetPairGalois.reference_planes_fixed_or_exchanged
#print axioms FKNDetPairGalois.mem_realVectors
#print axioms FKNDetPairGalois.realPartVector_eq
#print axioms FKNDetPairGalois.imaginaryPartVector_eq
#print axioms FKNDetPairGalois.conjugateVector_realPart
#print axioms FKNDetPairGalois.conjugateVector_imaginaryPart
#print axioms FKNDetPairGalois.realPart_add_I_imaginaryPart
#print axioms FKNDetPairGalois.conjugateVector_mem_of_fixed
#print axioms FKNDetPairGalois.real_imaginary_parts_mem
#print axioms FKNDetPairGalois.fixed_plane_complex_span_realVectors

/-! ## FKNDetZeroSetPair -/
#print axioms FKNDetZeroSetPair.sectionValue_graph
#print axioms FKNDetZeroSetPair.exists_sectionValue_neg_one
#print axioms FKNDetZeroSetPair.exists_sectionValue_ne_zero
#print axioms FKNDetZeroSetPair.sections_proportional_of_relative_graphs
#print axioms FKNDetZeroSetPair.sections_proportional_of_zero_sets
#print axioms FKNDetZeroSetPair.sections_proportional_of_zero_inclusion
#print axioms FKNDetZeroSetPair.section_scalar_unique
#print axioms FKNDetZeroSetPair.zero_sets_of_sections_proportional
#print axioms FKNDetZeroSetPair.zero_sets_equal_of_inclusion
#print axioms FKNDetZeroSetPair.zero_sets_determine_reference_pair
#print axioms FKNDetZeroSetPair.zero_inclusion_determines_reference_pair
#print axioms FKNDetZeroSetPair.conjugate_sections_proportional_of_zero_set
#print axioms FKNDetZeroSetPair.reference_pair_stable_of_zero_set_conjugation
#print axioms FKNDetZeroSetPair.reference_planes_fixed_or_exchanged_of_zero_set_conjugation
#print axioms FKNDetZeroSetPair.conjugate_section_scalar_norm_one
#print axioms FKNDetZeroSetPair.exists_conjugate_ratio
#print axioms FKNDetZeroSetPair.exists_real_rescaling_of_zero_set_conjugation
#print axioms FKNDetZeroSetPair.real_values_on_fixed_frames

/-! ## FKNEvenSignSeparation -/
#print axioms FKNEvenSignSeparation.graphFrame_map
#print axioms FKNEvenSignSeparation.sectionValue_top_reflection
#print axioms FKNEvenSignSeparation.real_graph_proportionality
#print axioms FKNEvenSignSeparation.graphLine_eval_real
#print axioms FKNEvenSignSeparation.graphLine_eval_I
#print axioms FKNEvenSignSeparation.real_graphLine_isSymm
#print axioms FKNEvenSignSeparation.complexify_graph_identity
#print axioms FKNEvenSignSeparation.sectionValue_complexBlockScale
#print axioms FKNEvenSignSeparation.cancel_diagonal_pair
#print axioms FKNEvenSignSeparation.sign_change_preserves_complex_pair
#print axioms FKNEvenSignSeparation.complex_pair_block_shape
#print axioms FKNEvenSignSeparation.sign_change_forces_block_shape
#print axioms FKNEvenSignSeparation.real_pair_of_block_shape
#print axioms FKNEvenSignSeparation.sign_change_preserves_real_pair
#print axioms FKNEvenSignSeparation.even_signs_distinct_on_graphs
#print axioms FKNEvenSignSeparation.even_signs_distinct

/-! ## FKNExactDeterminants -/
#print axioms FKNExactDeterminants.rowPerm_apply
#print axioms FKNExactDeterminants.rowPerm_sign
#print axioms FKNExactDeterminants.elimination_mul_permuted_plus
#print axioms FKNExactDeterminants.elimination_lower
#print axioms FKNExactDeterminants.upper_triangular
#print axioms FKNExactDeterminants.elimination_det
#print axioms FKNExactDeterminants.upper_det
#print axioms FKNExactDeterminants.permuted_plus_det
#print axioms FKNExactDeterminants.M_plus_det
#print axioms FKNExactDeterminants.chiralityChange_mul_plus
#print axioms FKNExactDeterminants.chiralityChange_det
#print axioms FKNExactDeterminants.M_minus_det_eq_neg
#print axioms FKNExactDeterminants.M_minus_det
#print axioms FKNExactDeterminants.exact_determinants
#print axioms FKNExactDeterminants.M_plus_transpose_det
#print axioms FKNExactDeterminants.M_minus_transpose_det
#print axioms FKNExactDeterminants.M_plus_rat_det
#print axioms FKNExactDeterminants.M_minus_rat_det
#print axioms FKNExactDeterminants.M_plus_rat_transpose_det
#print axioms FKNExactDeterminants.M_minus_rat_transpose_det
#print axioms FKNExactDeterminants.M_plus_abs_det
#print axioms FKNExactDeterminants.M_minus_abs_det
#print axioms FKNExactDeterminants.abs_determinants_eq

/-! ## FKNExchangedComplexSection -/
#print axioms FKNExchangedComplexSection.framePolynomial_eval_real
#print axioms FKNExchangedComplexSection.framePolynomial_eval_I
#print axioms FKNExchangedComplexSection.polynomial_zero_of_real_evaluations
#print axioms FKNExchangedComplexSection.polynomial_eq_of_real_evaluations
#print axioms FKNExchangedComplexSection.incidenceDet_map
#print axioms FKNExchangedComplexSection.positiveIncidence_eq_incidenceDet
#print axioms FKNExchangedComplexSection.negativeIncidence_eq_incidenceDet
#print axioms FKNExchangedComplexSection.constantMatrix_eval
#print axioms FKNExchangedComplexSection.sectionPolynomial_eval
#print axioms FKNExchangedComplexSection.incidencePolynomial_eval
#print axioms FKNExchangedComplexSection.section_incidence_interpolation
#print axioms FKNExchangedComplexSection.sub_conjugate_eq
#print axioms FKNExchangedComplexSection.imaginary_part_as_difference
#print axioms FKNExchangedComplexSection.real_imaginary_section_interpolation
#print axioms FKNExchangedComplexSection.exchanged_complex_section_normal_form
#print axioms FKNExchangedComplexSection.exchanged_complex_section_zero_iff
#print axioms FKNExchangedComplexSection.incidence_difference_real_zero_iff
#print axioms FKNExchangedComplexSection.exchanged_real_zero_transport
#print axioms FKNExchangedComplexSection.incidenceCayley_symplectic
#print axioms FKNExchangedComplexSection.incidenceCayley_graphs
#print axioms FKNExchangedComplexSection.incidenceCayley_lower
#print axioms FKNExchangedComplexSection.incidenceCayley_upper
#print axioms FKNExchangedComplexSection.section_blockCongruence_cayley
#print axioms FKNExchangedComplexSection.reference_ranges_of_graph_images
#print axioms FKNExchangedComplexSection.exists_incidence_difference_presentation
#print axioms FKNExchangedComplexSection.incidence_difference_reference_pair
#print axioms FKNExchangedComplexSection.exchanged_complex_normal_form_with_pair

/-! ## FKNExchangedPairForm -/
#print axioms FKNExchangedPairForm.firstFrame_vector
#print axioms FKNExchangedPairForm.secondFrame_vector
#print axioms FKNExchangedPairForm.firstFrame_range
#print axioms FKNExchangedPairForm.secondFrame_range
#print axioms FKNExchangedPairForm.inverseFrames_pairing
#print axioms FKNExchangedPairForm.firstFrame_lagrangian
#print axioms FKNExchangedPairForm.conjugate_frameVector
#print axioms FKNExchangedPairForm.conjugateFirst_mem
#print axioms FKNExchangedPairForm.conjugateFirst_relative
#print axioms FKNExchangedPairForm.conjugateFirst_factor
#print axioms FKNExchangedPairForm.exchangeCoordinates_isUnit
#print axioms FKNExchangedPairForm.J_conjTranspose
#print axioms FKNExchangedPairForm.hermitianGram_isHermitian
#print axioms FKNExchangedPairForm.exchangedGram_isHermitian
#print axioms FKNExchangedPairForm.exchangedGram_eq
#print axioms FKNExchangedPairForm.exchangedGram_isUnit
#print axioms FKNExchangedPairForm.spectralScale_ne_zero
#print axioms FKNExchangedPairForm.spectralScale_normalize
#print axioms FKNExchangedPairForm.exists_signature_congruence
#print axioms FKNExchangedPairForm.hermitianGram_mul
#print axioms FKNExchangedPairForm.exists_normalized_exchanged_frame
#print axioms FKNExchangedPairForm.complexify_injective
#print axioms FKNExchangedPairForm.realFrame_eq
#print axioms FKNExchangedPairForm.imagFrame_eq
#print axioms FKNExchangedPairForm.complexify_pairing
#print axioms FKNExchangedPairForm.real_imag_pairings
#print axioms FKNExchangedPairForm.normalized_frame_isotropic
#print axioms FKNExchangedPairForm.exists_normalized_real_imag_pairings
#print axioms FKNExchangedPairForm.frame_range_mul
#print axioms FKNExchangedPairForm.normalized_frame_range
#print axioms FKNExchangedPairForm.normalized_frame_lagrangian
#print axioms FKNExchangedPairForm.fixed_or_exchanged_with_form

/-! ## FKNExchangedPhase -/
#print axioms FKNExchangedPhase.conjugate_positiveGraph
#print axioms FKNExchangedPhase.conjugate_negativeGraph
#print axioms FKNExchangedPhase.negativeIncidence_conjugate
#print axioms FKNExchangedPhase.negativeIncidence_real
#print axioms FKNExchangedPhase.incidence_standardGraphs
#print axioms FKNExchangedPhase.coefficients_conjugate
#print axioms FKNExchangedPhase.exists_conjugate_incidence_coefficients
#print axioms FKNExchangedPhase.phaseRotation_symplectic
#print axioms FKNExchangedPhase.positive_rows_rotation
#print axioms FKNExchangedPhase.positiveIncidence_rotation
#print axioms FKNExchangedPhase.exists_imaginary_phase
#print axioms FKNExchangedPhase.onePhase_prod
#print axioms FKNExchangedPhase.onePhase_normSq
#print axioms FKNExchangedPhase.negativeIncidence_rotation_real
#print axioms FKNExchangedPhase.imaginary_coefficient_identity
#print axioms FKNExchangedPhase.exchanged_real_section_normal_form
#print axioms FKNExchangedPhase.exchanged_real_section_zero_iff
#print axioms FKNExchangedPhase.exchanged_real_graph_equation

/-! ## FKNExchangedRealBasis -/
#print axioms FKNExchangedRealBasis.signMatrix_square
#print axioms FKNExchangedRealBasis.complexMatrix_signMatrix
#print axioms FKNExchangedRealBasis.complexSign_square
#print axioms FKNExchangedRealBasis.reverse_pairing
#print axioms FKNExchangedRealBasis.basisMatrix_symplectic
#print axioms FKNExchangedRealBasis.real_add_I_imag
#print axioms FKNExchangedRealBasis.real_sub_I_imag
#print axioms FKNExchangedRealBasis.complexMatrix_basisMatrix
#print axioms FKNExchangedRealBasis.basisMatrix_graph_plus
#print axioms FKNExchangedRealBasis.basisMatrix_graph_minus
#print axioms FKNExchangedRealBasis.isUnit_smul_matrix
#print axioms FKNExchangedRealBasis.conjugateMatrix_isUnit
#print axioms FKNExchangedRealBasis.exists_exchanged_real_basis
#print axioms FKNExchangedRealBasis.standardGraphs_lagrangian
#print axioms FKNExchangedRealBasis.exchanged_reference_ranges
#print axioms FKNExchangedRealBasis.graph_decomposition
#print axioms FKNExchangedRealBasis.section_of_graph_images
#print axioms FKNExchangedRealBasis.firstFrame_relative
#print axioms FKNExchangedRealBasis.secondFrame_relative
#print axioms FKNExchangedRealBasis.exists_exchanged_section_pullback
#print axioms FKNExchangedRealBasis.incidence_graph

/-! ## FKNExplicitDetSolution -/
#print axioms FKNExplicitDetSolution.potential_eq
#print axioms FKNExplicitDetSolution.potential_analyticAt
#print axioms FKNExplicitDetSolution.potential_analyticAt_zero
#print axioms FKNExplicitDetSolution.eventually_denominator_ne_zero
#print axioms FKNExplicitDetSolution.active_block_det
#print axioms FKNExplicitDetSolution.hessianFormula_zero
#print axioms FKNExplicitDetSolution.hessianFormula_blocks
#print axioms FKNExplicitDetSolution.hessianFormula_det
#print axioms FKNExplicitDetSolution.quadratic_fderiv
#print axioms FKNExplicitDetSolution.potential_fderiv
#print axioms FKNExplicitDetSolution.firstFormula_fderiv
#print axioms FKNExplicitDetSolution.potential_hessian
#print axioms FKNExplicitDetSolution.potential_hessian_eventually
#print axioms FKNExplicitDetSolution.potential_hessian_zero
#print axioms FKNExplicitDetSolution.hessianFormula_metricFirst_zero
#print axioms FKNExplicitDetSolution.potential_third_zero
#print axioms FKNExplicitDetSolution.potential_determinantSolution
#print axioms FKNExplicitDetSolution.potential_nonflat
#print axioms FKNExplicitDetSolution.analytic_determinant_nonflat

/-! ## FKNFiniteTypeUniqueness -/
#print axioms FKNFiniteTypeUniqueness.smul_mem_ball_zero
#print axioms FKNFiniteTypeUniqueness.hasDerivAt_radial
#print axioms FKNFiniteTypeUniqueness.lipschitzOnWith_slice_apply
#print axioms FKNFiniteTypeUniqueness.firstOrder_germ_unique
#print axioms FKNFiniteTypeUniqueness.threeJetState_contDiff
#print axioms FKNFiniteTypeUniqueness.radialODE_unique
#print axioms FKNFiniteTypeUniqueness.analytic_continuation
#print axioms FKNFiniteTypeUniqueness.finiteTypeUniqueness
#print axioms FKNFiniteTypeUniqueness.analytic_eqOn_of_same_third_jet

/-! ## FKNGTCovariance -/
#print axioms FKNGTCovariance.conormal_apply
#print axioms FKNGTCovariance.conormal_rankOne
#print axioms FKNGTCovariance.conormal_symOuter
#print axioms FKNGTCovariance.gtClearedPoly_expanded
#print axioms FKNGTCovariance.unit_scalar_cancellation
#print axioms FKNGTCovariance.shear_scalar_cancellation
#print axioms FKNGTCovariance.unitH_apply
#print axioms FKNGTCovariance.gDot_smul
#print axioms FKNGTCovariance.unit_pairing_zero_iff
#print axioms FKNGTCovariance.unit_cleared_covariance
#print axioms FKNGTCovariance.unit_residual_invariant
#print axioms FKNGTCovariance.unit_B_invariant
#print axioms FKNGTCovariance.shearH_apply
#print axioms FKNGTCovariance.outer_sandwich
#print axioms FKNGTCovariance.conormal_outer
#print axioms FKNGTCovariance.symOuter_as_sum
#print axioms FKNGTCovariance.shearC_rankOne
#print axioms FKNGTCovariance.conormal_shearC_rankOne
#print axioms FKNGTCovariance.conormal_shearC_mixed
#print axioms FKNGTCovariance.conormal_rank_chain
#print axioms FKNGTCovariance.conormal_shearD_rankOne
#print axioms FKNGTCovariance.shear_h_transformation
#print axioms FKNGTCovariance.shear_T_transformation
#print axioms FKNGTCovariance.shear_cleared_invariant
#print axioms FKNGTCovariance.shear_residual_invariant
#print axioms FKNGTCovariance.shear_B_transformation
#print axioms FKNGTCovariance.congrMap_outer
#print axioms FKNGTCovariance.congrMap_rankOne
#print axioms FKNGTCovariance.congrMap_symOuter
#print axioms FKNGTCovariance.congr_pairing
#print axioms FKNGTCovariance.congr_residual_pullback
#print axioms FKNGTCovariance.inverse_transpose_transport
#print axioms FKNGTCovariance.congr_residual_invariant
#print axioms FKNGTCovariance.congr_pairing_invariant
#print axioms FKNGTCovariance.gtResidual_composite_invariant
#print axioms FKNGTCovariance.gtResidual_vanishing_invariant
#print axioms FKNGTCovariance.adapted_chart_divided_residual
#print axioms FKNGTCovariance.composite_adapted_forces_c_zero
#print axioms FKNGTCovariance.substitutionPoly_eval
#print axioms FKNGTCovariance.substitution_coeff_one
#print axioms FKNGTCovariance.substitution_coeff_two
#print axioms FKNGTCovariance.substitution_coeff_three
#print axioms FKNGTCovariance.shear_coeff_one
#print axioms FKNGTCovariance.shear_coeff_two
#print axioms FKNGTCovariance.shear_coeff_three
#print axioms FKNGTCovariance.unit_coeff_one
#print axioms FKNGTCovariance.unit_coeff_two
#print axioms FKNGTCovariance.unit_coeff_three
#print axioms FKNGTCovariance.shear_coeff_two_polarized
#print axioms FKNGTCovariance.shear_coeff_three_polarized
#print axioms FKNGTCovariance.unit_coeff_two_polarized
#print axioms FKNGTCovariance.unit_coeff_three_polarized
#print axioms FKNGTCovariance.congr_taylor_substitution
#print axioms FKNGTCovariance.composite_pairing
#print axioms FKNGTCovariance.composite_pairing_zero_iff
#print axioms FKNGTCovariance.conormal_smul
#print axioms FKNGTCovariance.unit_symbol_coefficient
#print axioms FKNGTCovariance.unitPoly_eval
#print axioms FKNGTCovariance.shear_coeff_zero
#print axioms FKNGTCovariance.transformed_coeff_one
#print axioms FKNGTCovariance.transformed_coeff_two
#print axioms FKNGTCovariance.transformed_coeff_three
#print axioms FKNGTCovariance.shear_block_symplectic
#print axioms FKNGTCovariance.symplectic_stabilizer_factorization
#print axioms FKNGTCovariance.shear_series_remainder

/-! ## FKNGTDerivation -/
#print axioms FKNGTDerivation.dual_fst
#print axioms FKNGTDerivation.dual_snd
#print axioms FKNGTDerivation.firstCoeff_eq
#print axioms FKNGTDerivation.linear_add_smul
#print axioms FKNGTDerivation.firstJet_eq
#print axioms FKNGTDerivation.TaylorData.third_cycle
#print axioms FKNGTDerivation.secondJet_eq
#print axioms FKNGTDerivation.firstJet_fixed
#print axioms FKNGTDerivation.secondJet_fixed
#print axioms FKNGTDerivation.rankJet_eq
#print axioms FKNGTDerivation.symOuter_comm
#print axioms FKNGTDerivation.linear_symOuter
#print axioms FKNGTDerivation.outerJet_eq
#print axioms FKNGTDerivation.linear_add
#print axioms FKNGTDerivation.pairingJet_eq
#print axioms FKNGTDerivation.hessianJet_eq
#print axioms FKNGTDerivation.pairingJet_isUnit
#print axioms FKNGTDerivation.dual_quotient_coeff
#print axioms FKNGTDerivation.symOuter_lin_right
#print axioms FKNGTDerivation.symOuter_lin_left
#print axioms FKNGTDerivation.rankOne_scale
#print axioms FKNGTDerivation.gDot_scale_left
#print axioms FKNGTDerivation.gDot_scale_right
#print axioms FKNGTDerivation.B_homogeneous
#print axioms FKNGTDerivation.symOuter_scale_right
#print axioms FKNGTDerivation.BJet_coeff
#print axioms FKNGTDerivation.DzT_eq
#print axioms FKNGTDerivation.DzB_eq
#print axioms FKNGTDerivation.gt_residual_cleared_eq
#print axioms FKNGTDerivation.gt_at_t_zero
#print axioms FKNGTDerivation.gt_t_sq_residual
#print axioms FKNGTDerivation.regularizedResidual_agrees
#print axioms FKNGTDerivation.gt_doublePole_coeff
#print axioms FKNGTDerivation.symOuter_self
#print axioms FKNGTDerivation.gDot_lin_add_left
#print axioms FKNGTDerivation.gDot_lin_add_right
#print axioms FKNGTDerivation.BJet_motion_linear
#print axioms FKNGTDerivation.BJet_euler_motion
#print axioms FKNGTDerivation.normalizedDzB_eq
#print axioms FKNGTDerivation.euler_normalisation
#print axioms FKNGTDerivation.model_line_expansion
#print axioms FKNGTDerivation.BJet_fst
#print axioms FKNGTDerivation.pairingJet_fixed
#print axioms FKNGTDerivation.base_motion_tangent
#print axioms FKNGTDerivation.null_motion_preserved

/-! ## FKNGibbonsTsarev -/
#print axioms FKNGibbonsTsarev.gDot_eq_dotProduct
#print axioms FKNGibbonsTsarev.gDot_comm
#print axioms FKNGibbonsTsarev.gDot_lin_left
#print axioms FKNGibbonsTsarev.gDot_lin_right
#print axioms FKNGibbonsTsarev.wVec_orthogonal_z
#print axioms FKNGibbonsTsarev.wVec_norm_sq
#print axioms FKNGibbonsTsarev.rankOne_sub
#print axioms FKNGibbonsTsarev.wVec_rankOne_identity
#print axioms FKNGibbonsTsarev.gtClearedPoly_eq_doublePole_of_orth
#print axioms FKNGibbonsTsarev.gt_cleared_poly_at_t_zero
#print axioms FKNGibbonsTsarev.gt_doublePole_forces_vanishing_dichotomy
#print axioms FKNGibbonsTsarev.wVec_surjective_witness
#print axioms FKNGibbonsTsarev.e3Polar_rankOne
#print axioms FKNGibbonsTsarev.adapted_chart_gt_residual
#print axioms FKNGibbonsTsarev.adapted_chart_gt_forces_c_zero
#print axioms FKNGibbonsTsarev.gDot_one
#print axioms FKNGibbonsTsarev.explicit_null_triple_pairings
#print axioms FKNGibbonsTsarev.exists_regular_null_triple

/-! ## FKNInertiaTransport -/
#print axioms FKNInertiaTransport.complexMatrix_conjTranspose
#print axioms FKNInertiaTransport.hermitianGram_real_symplectic
#print axioms FKNInertiaTransport.frames_same_range_right_unit
#print axioms FKNInertiaTransport.same_range_normalized_inertia
#print axioms FKNInertiaTransport.firstFrame_mul_real
#print axioms FKNInertiaTransport.firstFrame_gram_mul_real
#print axioms FKNInertiaTransport.reference_pair_of_real_zero_transport
#print axioms FKNInertiaTransport.reference_matching_of_real_zero_transport
#print axioms FKNInertiaTransport.firstFrame_normalization_mul_real
#print axioms FKNInertiaTransport.secondFrame_lagrangian
#print axioms FKNInertiaTransport.signature_counts_of_real_zero_transport
#print axioms FKNInertiaTransport.min_counts_of_real_zero_transport
#print axioms FKNInertiaTransport.exchanged_zero_transport_has_normalizations

/-! ## FKNLagrangianCharts -/
#print axioms FKNLagrangianCharts.enm1Line_eval
#print axioms FKNLagrangianCharts.enm1_polynomialOnLines
#print axioms FKNLagrangianCharts.enm1Line_zero
#print axioms FKNLagrangianCharts.enm1_smul
#print axioms FKNLagrangianCharts.enm1Line_natDegree
#print axioms FKNLagrangianCharts.enm1_orderAtLeast_zero
#print axioms FKNLagrangianCharts.shear_preserves_frame
#print axioms FKNLagrangianCharts.finiteCoord_isSymm
#print axioms FKNLagrangianCharts.inverseCoord_isSymm
#print axioms FKNLagrangianCharts.inverseCoord_zero_iff
#print axioms FKNLagrangianCharts.inverseCoord_shear
#print axioms FKNLagrangianCharts.trace_shear
#print axioms FKNLagrangianCharts.trace_inverse_shearCoord
#print axioms FKNLagrangianCharts.enm1_eq_det_mul_trace_inv
#print axioms FKNLagrangianCharts.enm1_shearCoord
#print axioms FKNLagrangianCharts.enm1_traceFree_shear
#print axioms FKNLagrangianCharts.traceSection_finite
#print axioms FKNLagrangianCharts.traceSection_inverse
#print axioms FKNLagrangianCharts.traceSection_shear
#print axioms FKNLagrangianCharts.traceSection_traceFree_shear
#print axioms FKNLagrangianCharts.inverseCoord_reframe
#print axioms FKNLagrangianCharts.finiteCoord_reframe
#print axioms FKNLagrangianCharts.traceSection_reframe
#print axioms FKNLagrangianCharts.traceAdjuster_properties
#print axioms FKNLagrangianCharts.traceAdjuster_restrict_zero
#print axioms FKNLagrangianCharts.orderAtLeast_mono
#print axioms FKNLagrangianCharts.inverseCongruence_isSymm
#print axioms FKNLagrangianCharts.shearLinearEquiv_formula
#print axioms FKNLagrangianCharts.shearLinearEquiv_tangent_equation
#print axioms FKNLagrangianCharts.shearLinearEquiv_tangent_unique
#print axioms FKNLagrangianCharts.RepresentsLine.unique
#print axioms FKNLagrangianCharts.enm1Line_reflect
#print axioms FKNLagrangianCharts.enm1Line_coeff_pred
#print axioms FKNLagrangianCharts.orderAtLeast_iff_dvd
#print axioms FKNLagrangianCharts.orderAtLeast_mul_unit_iff
#print axioms FKNLagrangianCharts.SameLocalEquation.orderAtLeast_iff
#print axioms FKNLagrangianCharts.trace_representsLine
#print axioms FKNLagrangianCharts.trace_polynomialOnLines
#print axioms FKNLagrangianCharts.trace_orderAtLeast_one_iff
#print axioms FKNLagrangianCharts.trace_not_orderAtLeast_two
#print axioms FKNLagrangianCharts.finiteChart_no_highOrder
#print axioms FKNLagrangianCharts.orderAtLeast_linearEquiv
#print axioms FKNLagrangianCharts.orderAtLeast_translate
#print axioms FKNLagrangianCharts.orderAtLeast_shear_linearPart
#print axioms FKNLagrangianCharts.enm1_not_orderAtLeast_n_zero
#print axioms FKNLagrangianCharts.Linfty_unique_highOrder_inverseChart
#print axioms FKNLagrangianCharts.enm1_not_highOrder_of_ne_zero
#print axioms FKNLagrangianCharts.Linfty_unique_highOrder
#print axioms FKNLagrangianCharts.traceFreeDiagonal_properties
#print axioms FKNLagrangianCharts.traceFreeDiagonal_det_ne_zero
#print axioms FKNLagrangianCharts.exists_traceFree_shear_into_inverseChart_of_finiteChart
#print axioms FKNLagrangianCharts.exists_traceFree_shear_into_inverseChart_of_inverseChart
#print axioms FKNLagrangianCharts.exists_trace_adjustment_on_hyperplane

/-! ## FKNLagrangianChartsGlobal -/
#print axioms FKNLagrangianChartsGlobal.common_kernel_eq_zero
#print axioms FKNLagrangianChartsGlobal.exists_symmetric_shear_of_common_kernel_eq_zero
#print axioms FKNLagrangianChartsGlobal.exists_symmetric_shear_into_inverseChart
#print axioms FKNLagrangianChartsGlobal.restriction_matrix_zero
#print axioms FKNLagrangianChartsGlobal.inverseChart_of_restriction_zero
#print axioms FKNLagrangianChartsGlobal.exists_traceFree_shear_into_inverseChart
#print axioms FKNLagrangianChartsGlobal.pulledBackTraceSection_eq
#print axioms FKNLagrangianChartsGlobal.sheared_inverseChart_reconstruct
#print axioms FKNLagrangianChartsGlobal.pulledBackTraceSection_orderAtLeast_iff
#print axioms FKNLagrangianChartsGlobal.Linfty_unique_global

/-! ## FKNMainTheorems -/
#print axioms FKNMainTheorems.scalarJet_unique
#print axioms FKNMainTheorems.theoremA_twoFlat_classification
#print axioms FKNMainTheorems.determinant_excluded
#print axioms FKNMainTheorems.theoremB_conformalFlatness_iff_linearizable
#print axioms FKNMainTheorems.theoremB_disconnected_counterexample
#print axioms FKNMainTheorems.theorem_realDescent_linear_and_det
#print axioms FKNMainTheorems.theoremC_conditional_on_pointed_R

/-! ## FKNNullPairDichotomy -/
#print axioms FKNNullPairDichotomy.exists_null_dual
#print axioms FKNNullPairDichotomy.finrank_span_triple_le
#print axioms FKNNullPairDichotomy.finrank_span_singleton_le
#print axioms FKNNullPairDichotomy.exists_transverse_nonisotropic
#print axioms FKNNullPairDichotomy.finrank_span_pair_le
#print axioms FKNNullPairDichotomy.exists_mem_notMem_of_finrank
#print axioms FKNNullPairDichotomy.exists_orthogonal_null_partner
#print axioms FKNNullPairDichotomy.linear_matrix_expansion
#print axioms FKNNullPairDichotomy.eval_quadPoly
#print axioms FKNNullPairDichotomy.polynomial_zero_of_eval_nonzero
#print axioms FKNNullPairDichotomy.exists_nonzero_eval
#print axioms FKNNullPairDichotomy.rankOne_smul
#print axioms FKNNullPairDichotomy.gDot_eq_bilin
#print axioms FKNNullPairDichotomy.h_vanishes_on_independent_null_pairs
#print axioms FKNNullPairDichotomy.h_diagonal_vanishes_with_partner
#print axioms FKNNullPairDichotomy.h_vanishes_on_null_pairs
#print axioms FKNNullPairDichotomy.h_vanishes_of_gtCleared

/-! ## FKNNullPairToTwoFlat -/
#print axioms FKNNullPairToTwoFlat.eval_quarticPolynomial
#print axioms FKNNullPairToTwoFlat.eval_normPolynomial
#print axioms FKNNullPairToTwoFlat.tensorQuartic_smul
#print axioms FKNNullPairToTwoFlat.map_tensorQuartic
#print axioms FKNNullPairToTwoFlat.dot_comm
#print axioms FKNNullPairToTwoFlat.null_projection
#print axioms FKNNullPairToTwoFlat.nullLinear_irreducible
#print axioms FKNNullPairToTwoFlat.nullLinear_not_dvd_norm
#print axioms FKNNullPairToTwoFlat.quartic_dvd_of_null_vanishing
#print axioms FKNNullPairToTwoFlat.rankOne_isSymm
#print axioms FKNNullPairToTwoFlat.symProduct_isSymm
#print axioms FKNNullPairToTwoFlat.rankOne_expansion
#print axioms FKNNullPairToTwoFlat.eval_hessianQuartic
#print axioms FKNNullPairToTwoFlat.quartic_zero_on_null
#print axioms FKNNullPairToTwoFlat.quartic_divisible_of_null_pair_vanishing
#print axioms FKNNullPairToTwoFlat.symProduct_comm
#print axioms FKNNullPairToTwoFlat.symProduct_self
#print axioms FKNNullPairToTwoFlat.symProduct_line_left
#print axioms FKNNullPairToTwoFlat.symProduct_line_right
#print axioms FKNNullPairToTwoFlat.rankOne_line
#print axioms FKNNullPairToTwoFlat.dot_lines
#print axioms FKNNullPairToTwoFlat.curvature_line_first
#print axioms FKNNullPairToTwoFlat.curvature_line_second
#print axioms FKNNullPairToTwoFlat.curvature_line_third
#print axioms FKNNullPairToTwoFlat.curvature_line_fourth
#print axioms FKNNullPairToTwoFlat.curvature_pair_swap
#print axioms FKNNullPairToTwoFlat.curvature_sectional_lines
#print axioms FKNNullPairToTwoFlat.curvature_zero_on_null_pair
#print axioms FKNNullPairToTwoFlat.symProduct_basis
#print axioms FKNNullPairToTwoFlat.curvature_basis
#print axioms FKNNullPairToTwoFlat.dot_basis
#print axioms FKNNullPairToTwoFlat.gauss_null_sign_identities
#print axioms FKNNullPairToTwoFlat.symPair_comm
#print axioms FKNNullPairToTwoFlat.gauss_symmetries
#print axioms FKNNullPairToTwoFlat.kulkarni_symmetries
#print axioms FKNNullPairToTwoFlat.CurvatureSymmetries.sub
#print axioms FKNNullPairToTwoFlat.CurvatureSymmetries.diag_first
#print axioms FKNNullPairToTwoFlat.CurvatureSymmetries.diag_last
#print axioms FKNNullPairToTwoFlat.CurvatureSymmetries.swap_both
#print axioms FKNNullPairToTwoFlat.traceFree_curvature_zero_of_null_signs
#print axioms FKNNullPairToTwoFlat.ricciMatrix_isSymm
#print axioms FKNNullPairToTwoFlat.schouten_isSymm
#print axioms FKNNullPairToTwoFlat.schouten_contraction
#print axioms FKNNullPairToTwoFlat.weyl_trace
#print axioms FKNNullPairToTwoFlat.weyl_gauss_zero_of_null_pair_vanishing
#print axioms FKNNullPairToTwoFlat.twoFlat_invariants_of_null_pair_vanishing
#print axioms FKNNullPairToTwoFlat.symmetrizeLinear_isSymm
#print axioms FKNNullPairToTwoFlat.symmetrizeLinear_eq
#print axioms FKNNullPairToTwoFlat.symmetricExtension_apply
#print axioms FKNNullPairToTwoFlat.twoFlat_invariants_of_null_pair_vanishing_on_symm

/-! ## FKNPairTypeSeparation -/
#print axioms FKNPairTypeSeparation.conjugateMatrix_complexMatrix
#print axioms FKNPairTypeSeparation.conjugateSymplectic_complexSymplectic
#print axioms FKNPairTypeSeparation.real_planeAction_commutes_conjugation
#print axioms FKNPairTypeSeparation.conjugatePlane_map_real
#print axioms FKNPairTypeSeparation.plane_map_injective
#print axioms FKNPairTypeSeparation.reference_planes_distinct
#print axioms FKNPairTypeSeparation.firstReference_mul_real
#print axioms FKNPairTypeSeparation.secondReference_mul_real
#print axioms FKNPairTypeSeparation.fixed_plane_map_real_iff
#print axioms FKNPairTypeSeparation.splitPair_mul_real
#print axioms FKNPairTypeSeparation.exchangedPair_mul_real
#print axioms FKNPairTypeSeparation.exchangedPair_reverse
#print axioms FKNPairTypeSeparation.splitPair_not_exchangedPair
#print axioms FKNPairTypeSeparation.splitPair_of_real_zero_transport
#print axioms FKNPairTypeSeparation.exchangedPair_of_real_zero_transport
#print axioms FKNPairTypeSeparation.no_real_zero_transport_split_exchanged
#print axioms FKNPairTypeSeparation.no_real_zero_transport_exchanged_split
#print axioms FKNPairTypeSeparation.splitPair_complexSymplectic
#print axioms FKNPairTypeSeparation.splitPair_one
#print axioms FKNPairTypeSeparation.sectionValue_complexBlockScale
#print axioms FKNPairTypeSeparation.complexBlockScale_reference_planes
#print axioms FKNPairTypeSeparation.splitPair_complexBlockScale
#print axioms FKNPairTypeSeparation.exists_negative_level_presentation
#print axioms FKNPairTypeSeparation.exists_split_sign_presentation
#print axioms FKNPairTypeSeparation.no_real_zero_transport_split_sign_exchanged

/-! ## FKNProlongation -/
#print axioms FKNProlongation.ricciTrace_kulkarniNomizu
#print axioms FKNProlongation.kulkarniNomizu_eq_zero_iff
#print axioms FKNProlongation.gauss_gauge
#print axioms FKNProlongation.gauss_ricci
#print axioms FKNProlongation.firstProlongation_eq_smul
#print axioms FKNProlongation.smul_in_firstProlongation
#print axioms FKNProlongation.traceCubePolar_nondegenerate
#print axioms FKNProlongation.secondProlongation_eq_zero

/-! ## FKNRank10Certificate -/
#print axioms FKNRank10Certificate.M_plus_mul_A_plus
#print axioms FKNRank10Certificate.M_minus_mul_A_minus
#print axioms FKNRank10Certificate.M_plus_det_ne_zero
#print axioms FKNRank10Certificate.M_minus_det_ne_zero
#print axioms FKNRank10Certificate.M_plus_rank
#print axioms FKNRank10Certificate.M_minus_rank
#print axioms FKNRank10Certificate.M_plus_rat_det_ne_zero
#print axioms FKNRank10Certificate.M_minus_rat_det_ne_zero
#print axioms FKNRank10Certificate.M_plus_rat_rank
#print axioms FKNRank10Certificate.M_minus_rat_rank
#print axioms FKNRank10Certificate.M_plus_mulVec_injective
#print axioms FKNRank10Certificate.M_minus_mulVec_injective
#print axioms FKNRank10Certificate.M_plus_rat_mulVec_injective
#print axioms FKNRank10Certificate.M_minus_rat_mulVec_injective
#print axioms FKNRank10Certificate.M_plus_rat_unique
#print axioms FKNRank10Certificate.M_minus_rat_unique
#print axioms FKNRank10Certificate.M_plus_rat_transpose_mulVec_injective
#print axioms FKNRank10Certificate.M_minus_rat_transpose_mulVec_injective
#print axioms FKNRank10Certificate.M_plus_selected_outputs_unique
#print axioms FKNRank10Certificate.M_minus_selected_outputs_unique

/-! ## FKNRationalChartOrder -/
#print axioms FKNRationalChartOrder.universalLine_map
#print axioms FKNRationalChartOrder.universalLine_dvd
#print axioms FKNRationalChartOrder.universalLine_specialize
#print axioms FKNRationalChartOrder.eval_nilpotent_arc
#print axioms FKNRationalChartOrder.jetMap_X_pow
#print axioms FKNRationalChartOrder.jetMap_eq_zero_iff
#print axioms FKNRationalChartOrder.jetMap_isUnit
#print axioms FKNRationalChartOrder.chartSection_map
#print axioms FKNRationalChartOrder.sectionPolynomial_eval
#print axioms FKNRationalChartOrder.sectionPolynomial_represents
#print axioms FKNRationalChartOrder.chartSection_order_iff
#print axioms FKNRationalChartOrder.frameSection_reframe
#print axioms FKNRationalChartOrder.chartSection_transport
#print axioms FKNRationalChartOrder.rational_arc
#print axioms FKNRationalChartOrder.linePolynomial_jet
#print axioms FKNRationalChartOrder.chartSection_order_transport
#print axioms FKNRationalChartOrder.transition_overlap
#print axioms FKNRationalChartOrder.chartSection_orderAtLeast_iff
#print axioms FKNRationalChartOrder.chartSection_eq_pulledBack
#print axioms FKNRationalChartOrder.chartSection_traceFree
#print axioms FKNRationalChartOrder.enm1_orderAtLeast_shear_iff
#print axioms FKNRationalChartOrder.frame_chart_transition
#print axioms FKNRationalChartOrder.frame_chart_orderAtLeast_iff
#print axioms FKNRationalChartOrder.pulledBack_orderAtLeast_iff
#print axioms FKNRationalChartOrder.global_frame_orderAtLeast_iff
#print axioms FKNRationalChartOrder.pulledBack_at_frame
#print axioms FKNRationalChartOrder.lagrangian_frame_chart_order
#print axioms FKNRationalChartOrder.Linfty_unique_every_covering_chart

/-! ## FKNRealDescent -/
#print axioms FKNRealDescent.deriv_tr_adj_involution
#print axioms FKNRealDescent.involution_trace_pairing_zero_imp_zero
#print axioms FKNRealDescent.directional_deriv_enm1_zero_imp_zero
#print axioms FKNRealDescent.det_infinitesimal_stabilizer
#print axioms FKNRealDescent.det_infinitesimal_stabilizer_converse
#print axioms FKNRealDescent.sigMatrix_sq_eq_one
#print axioms FKNRealDescent.sigMatrix_det_ne_zero
#print axioms FKNRealDescent.conjForm_zero
#print axioms FKNRealDescent.conjForm_det_factor
#print axioms FKNRealDescent.cayleyPolynomial_coeff_one
#print axioms FKNRealDescent.conjForm_cayley_eval
#print axioms FKNRealDescent.conjForm_odd_cayley
#print axioms FKNRealDescent.conjSymbol_isSymm
#print axioms FKNRealDescent.conjForm_directional_coeff_one
#print axioms FKNRealDescent.conjForm_linear_term
#print axioms FKNRealDescent.conjSymbol_det_ne_zero

/-! ## FKNRealFormsObstruction -/
#print axioms FKNRealFormsObstruction.sign_square
#print axioms FKNRealFormsObstruction.sign_ne_zero
#print axioms FKNRealFormsObstruction.signRoot_normalizes
#print axioms FKNRealFormsObstruction.complexLift_pairing
#print axioms FKNRealFormsObstruction.complex_signature_null_triple
#print axioms FKNRealFormsObstruction.complexified_gt_nonvanishing
#print axioms FKNRealFormsObstruction.both_cayley_signs_gt
#print axioms FKNRealFormsObstruction.conjForm_eq_signed_cayley
#print axioms FKNRealFormsObstruction.conjForm_zero_iff_cayley
#print axioms FKNRealFormsObstruction.signedCubic_symm
#print axioms FKNRealFormsObstruction.signedCubic_outside
#print axioms FKNRealFormsObstruction.signedCubic_aa
#print axioms FKNRealFormsObstruction.signedCubic_bb
#print axioms FKNRealFormsObstruction.signedCubic_ab
#print axioms FKNRealFormsObstruction.signedCubic_traceFree
#print axioms FKNRealFormsObstruction.signedCubic_curv_ab
#print axioms FKNRealFormsObstruction.signedCubic_curv_outside
#print axioms FKNRealFormsObstruction.signed_ricci_sectional
#print axioms FKNRealFormsObstruction.signed_ricci_balance
#print axioms FKNRealFormsObstruction.exists_equal_sign_frame
#print axioms FKNRealFormsObstruction.signedCubic_not_ricciType
#print axioms FKNRealFormsObstruction.real_signature_third_jet_obstruction
#print axioms FKNRealFormsObstruction.ordered_signature_signs
#print axioms FKNRealFormsObstruction.complexSignature_eq_map
#print axioms FKNRealFormsObstruction.signature_square
#print axioms FKNRealFormsObstruction.signature_det_ne_zero
#print axioms FKNRealFormsObstruction.conjugate_signature_eq_cayley
#print axioms FKNRealFormsObstruction.sigMatrix_third_jet_obstruction

/-! ## FKNSignatureOrdering -/
#print axioms FKNSignatureOrdering.minority_le_half
#print axioms FKNSignatureOrdering.orientedSigns_eq_or_neg
#print axioms FKNSignatureOrdering.orientedSigns_isSign
#print axioms FKNSignatureOrdering.negativeCount_orientedSigns
#print axioms FKNSignatureOrdering.negativeCount_standardSigns
#print axioms FKNSignatureOrdering.standardSigns_isSign
#print axioms FKNSignatureOrdering.exists_sign_permutation
#print axioms FKNSignatureOrdering.exists_ordering
#print axioms FKNSignatureOrdering.permutationMatrix_mul
#print axioms FKNSignatureOrdering.permutationMatrix_transpose_mul
#print axioms FKNSignatureOrdering.permutationMatrix_det_ne_zero
#print axioms FKNSignatureOrdering.blockPermutation_symplectic
#print axioms FKNSignatureOrdering.blockPermutation_frame
#print axioms FKNSignatureOrdering.complexSign_standardSigns
#print axioms FKNSignatureOrdering.positiveIncidence_neg_real
#print axioms FKNSignatureOrdering.positiveIncidence_neg_zero_iff
#print axioms FKNSignatureOrdering.orientedSigns_zero_iff
#print axioms FKNSignatureOrdering.positiveIncidence_permutation
#print axioms FKNSignatureOrdering.positiveIncidence_permutation_zero_iff
#print axioms FKNSignatureOrdering.standardDeterminant_factor
#print axioms FKNSignatureOrdering.standardDeterminant_zero_iff
#print axioms FKNSignatureOrdering.exists_ordered_frame_equation
#print axioms FKNSignatureOrdering.permutationMatrix_mul_transpose
#print axioms FKNSignatureOrdering.ordering_congruence
#print axioms FKNSignatureOrdering.exists_signed_ordering
#print axioms FKNSignatureOrdering.orderedGraph_isSymm
#print axioms FKNSignatureOrdering.blockPermutation_graph
#print axioms FKNSignatureOrdering.standardDeterminant_fromRows
#print axioms FKNSignatureOrdering.standardDeterminant_mul
#print axioms FKNSignatureOrdering.standardDeterminant_mul_zero_iff
#print axioms FKNSignatureOrdering.standardDeterminant_graph
#print axioms FKNSignatureOrdering.exists_ordered_graph_equation
#print axioms FKNSignatureOrdering.exchanged_ordered_normal_form

/-! ## FKNSplitLevelNormalization -/
#print axioms FKNSplitLevelNormalization.levelSection_reframe
#print axioms FKNSplitLevelNormalization.levelSection_map
#print axioms FKNSplitLevelNormalization.levelSection_graph
#print axioms FKNSplitLevelNormalization.complexMatrix_shear
#print axioms FKNSplitLevelNormalization.real_graph_identity_to_frames
#print axioms FKNSplitLevelNormalization.split_real_frame_normal_form
#print axioms FKNSplitLevelNormalization.levelSection_blockScale
#print axioms FKNSplitLevelNormalization.levelSection_swap
#print axioms FKNSplitLevelNormalization.exists_matrix_det
#print axioms FKNSplitLevelNormalization.exists_level_square
#print axioms FKNSplitLevelNormalization.normalize_nonzero_level
#print axioms FKNSplitLevelNormalization.split_normalized_frame_identity
#print axioms FKNSplitLevelNormalization.split_normalized_frame_zero_iff
#print axioms FKNSplitLevelNormalization.split_normalized_graph_zero_iff
#print axioms FKNSplitLevelNormalization.split_odd_normalization
#print axioms FKNSplitLevelNormalization.split_even_normalization
#print axioms FKNSplitLevelNormalization.pair_preserving_block_shape
#print axioms FKNSplitLevelNormalization.even_pair_image_det_product
#print axioms FKNSplitLevelNormalization.even_signs_distinct

/-! ## FKNSplitRealPair -/
#print axioms FKNSplitRealPair.complexMatrix_mul
#print axioms FKNSplitRealPair.complexMatrix_transpose
#print axioms FKNSplitRealPair.complexMatrix_J
#print axioms FKNSplitRealPair.complexMatrix_injective
#print axioms FKNSplitRealPair.pencilPolynomial_eval_real
#print axioms FKNSplitRealPair.pencilPolynomial_eval_I
#print axioms FKNSplitRealPair.exists_realPencil_det_ne_zero
#print axioms FKNSplitRealPair.column_first_mem
#print axioms FKNSplitRealPair.column_second_mem
#print axioms FKNSplitRealPair.column_realPencil
#print axioms FKNSplitRealPair.realPencil_first_mem
#print axioms FKNSplitRealPair.realPencil_second_mem
#print axioms FKNSplitRealPair.column_mul
#print axioms FKNSplitRealPair.relative_block_diagonal
#print axioms FKNSplitRealPair.crossPairing_isUnit
#print axioms FKNSplitRealPair.normalizedMatrix_symplectic
#print axioms FKNSplitRealPair.complexMatrix_zero
#print axioms FKNSplitRealPair.complexMatrix_one
#print axioms FKNSplitRealPair.complexMatrix_neg
#print axioms FKNSplitRealPair.complexMatrix_fromBlocks
#print axioms FKNSplitRealPair.gram_of_relative_diagonal
#print axioms FKNSplitRealPair.complexSymplectic_val
#print axioms FKNSplitRealPair.complexSymplectic_mul
#print axioms FKNSplitRealPair.complexSymplectic_one
#print axioms FKNSplitRealPair.complexSymplectic_inv
#print axioms FKNSplitRealPair.exists_real_symplectic_diagonal
#print axioms FKNSplitRealPair.diagonal_preserves_planes
#print axioms FKNSplitRealPair.split_reference_pair_real_presentation
#print axioms FKNSplitRealPair.planeAction_one_apply
#print axioms FKNSplitRealPair.map_planeAction_one
#print axioms FKNSplitRealPair.split_reference_pair_carried_to_coordinates
#print axioms FKNSplitRealPair.complexMatrix_fromRows
#print axioms FKNSplitRealPair.conjugateFrame_complexMatrix
#print axioms FKNSplitRealPair.section_diagonal
#print axioms FKNSplitRealPair.lagrangian_second
#print axioms FKNSplitRealPair.rescaled_section_real_value
#print axioms FKNSplitRealPair.split_real_section_normal_form
#print axioms FKNSplitRealPair.split_real_section_zero_iff

/-! ## FKNSymmetricChartOrder -/
#print axioms FKNSymmetricChartOrder.orderAtLeast_implies_symmetricOrderAtLeast
#print axioms FKNSymmetricChartOrder.symmetricOrderAtLeast_iff_dvd
#print axioms FKNSymmetricChartOrder.symmetricOrderAtLeast_mono
#print axioms FKNSymmetricChartOrder.symmetricPart_isSymm
#print axioms FKNSymmetricChartOrder.symmetricPart_eq
#print axioms FKNSymmetricChartOrder.symmetricPart_map
#print axioms FKNSymmetricChartOrder.symmetricPart_add
#print axioms FKNSymmetricChartOrder.symmetricPart_smul
#print axioms FKNSymmetricChartOrder.symmetricOrderAtLeast_projection
#print axioms FKNSymmetricChartOrder.symmetricPolynomial_eval
#print axioms FKNSymmetricChartOrder.linePolynomial_eval_matrix
#print axioms FKNSymmetricChartOrder.symmetricPolynomial_represents
#print axioms FKNSymmetricChartOrder.eval_symmetric_nilpotent_arc
#print axioms FKNSymmetricChartOrder.symmetric_rational_coordinate
#print axioms FKNSymmetricChartOrder.chartSection_symmetricOrder_transport
#print axioms FKNSymmetricChartOrder.symmetricOrderAtLeast_const_mul_iff
#print axioms FKNSymmetricChartOrder.enm1_symmetricOrderAtLeast_iff
#print axioms FKNSymmetricChartOrder.enm1_not_symmetricOrderAtLeast_n_zero
#print axioms FKNSymmetricChartOrder.chartSection_symmetricOrderAtLeast_iff
#print axioms FKNSymmetricChartOrder.enm1_symmetricOrderAtLeast_shear_iff
#print axioms FKNSymmetricChartOrder.pulledBack_symmetricOrderAtLeast_iff
#print axioms FKNSymmetricChartOrder.global_frame_symmetricOrderAtLeast_iff
#print axioms FKNSymmetricChartOrder.Linfty_unique_symmetric_traceFree_chart
#print axioms FKNSymmetricChartOrder.Linfty_unique_symmetric_every_covering_chart
#print axioms FKNSymmetricChartOrder.symmetric_ambient_highOrder_iff

/-! ## FKNTangentCurves -/
#print axioms FKNTangentCurves.traceCLM_apply
#print axioms FKNTangentCurves.trace_normalUnit
#print axioms FKNTangentCurves.normalUnit_isSymm
#print axioms FKNTangentCurves.trace_flatten
#print axioms FKNTangentCurves.flatten_zero
#print axioms FKNTangentCurves.flatten_isSymm
#print axioms FKNTangentCurves.isSymm_of_flatten
#print axioms FKNTangentCurves.flatten_isSymm_iff
#print axioms FKNTangentCurves.contDiffAt_flatten
#print axioms FKNTangentCurves.hasFDerivAt_flatten
#print axioms FKNTangentCurves.exists_localInverse
#print axioms FKNTangentCurves.exists_symmetric_tangent_curve
#print axioms FKNTangentCurves.tangentCurves_of_contDiffAt
#print axioms FKNTangentCurves.tangentCurves_of_normalizedData
#print axioms FKNTangentCurves.firstCondition_of_normalizedData
#print axioms FKNTangentCurves.ricci_derivative_eq_smul
#print axioms FKNTangentCurves.thirdDerivative_eq_traceCubePolar

/-! ## FKNThirdJetObstruction -/
#print axioms FKNThirdJetObstruction.ricciType_sectional_balance
#print axioms FKNThirdJetObstruction.sectional_zero_of_balance
#print axioms FKNThirdJetObstruction.witnessT_symm
#print axioms FKNThirdJetObstruction.witnessT_traceFree
#print axioms FKNThirdJetObstruction.hessianCurv_witnessT_0101
#print axioms FKNThirdJetObstruction.hessianCurv_witnessT_other
#print axioms FKNThirdJetObstruction.det_orbit_not_ricciType
#print axioms FKNThirdJetObstruction.det_orbit_third_jet_obstruction
#print axioms FKNThirdJetObstruction.disconnected_symbol_expansion
#print axioms FKNThirdJetObstruction.disconnected_zero_iff
#print axioms FKNThirdJetObstruction.disconnected_flat_counterexample
#print axioms FKNThirdJetObstruction.eq_zero_of_sq_eq_prime_mul_sq
#print axioms FKNThirdJetObstruction.eq_zero_of_sq_eq_prime_mul_sq_fractionRing

/-! ## FKNFirstJetDifferentiation -/
#print axioms FKNFirstJetDifferentiation.trace_annihilator
#print axioms FKNFirstJetDifferentiation.hasDerivAt_matrix_mul
#print axioms FKNFirstJetDifferentiation.hasDerivAt_trace
#print axioms FKNFirstJetDifferentiation.derivative_isSymm
#print axioms FKNFirstJetDifferentiation.thirdDerivative_swap
#print axioms FKNFirstJetDifferentiation.hasDerivAt_hessian_curve
#print axioms FKNFirstJetDifferentiation.differentiate_on_curve
#print axioms FKNFirstJetDifferentiation.ricci_derivative_isSymm
#print axioms FKNFirstJetDifferentiation.firstCondition_of_normalizedData
#print axioms FKNFirstJetDifferentiation.ricci_derivative_eq_smul
#print axioms FKNFirstJetDifferentiation.thirdDerivative_eq_traceCubePolar

/-! ## FKNFrameDensity -/
#print axioms FKNFrameDensity.shearPolynomial_eval
#print axioms FKNFrameDensity.shearFrame_zero
#print axioms FKNFrameDensity.isotropic_blocks
#print axioms FKNFrameDensity.rank_of_injective
#print axioms FKNFrameDensity.swapped_isLagrangianFrame
#print axioms FKNFrameDensity.shearFrame_isLagrangian
#print axioms FKNFrameDensity.shear_top_det_eval
#print axioms FKNFrameDensity.exists_shear_generically_in_graphChart
#print axioms FKNFrameDensity.graph_reframe
#print axioms FKNFrameDensity.polynomialOnShears_const_mul
#print axioms FKNFrameDensity.polynomialOnShears_sub
#print axioms FKNFrameDensity.vanishes_on_frames_of_graphs
#print axioms FKNFrameDensity.eq_on_frames_of_graphs
#print axioms FKNFrameDensity.framePolynomial_polynomialOnShears
#print axioms FKNFrameDensity.framePolynomial_vanishes_of_graphs
#print axioms FKNFrameDensity.sectionValue_reframe
#print axioms FKNFrameDensity.sectionValue_map
#print axioms FKNFrameDensity.pullback_section_polynomialOnShears
#print axioms FKNFrameDensity.pullback_sections_proportional
#print axioms FKNFrameDensity.presentation_pair_unique

/-! ## FKNGlobalDetPair -/
#print axioms FKNGlobalDetPair.lagrangian_map
#print axioms FKNGlobalDetPair.lagrangian_symplectic
#print axioms FKNGlobalDetPair.lagrangian_graph
#print axioms FKNGlobalDetPair.preservesSection_inv
#print axioms FKNGlobalDetPair.preservesSection_mul
#print axioms FKNGlobalDetPair.det_coeff_one
#print axioms FKNGlobalDetPair.congruenceCurve_first_jet
#print axioms FKNGlobalDetPair.lagrangian_adjugate
#print axioms FKNGlobalDetPair.congruenceCurve_section_coeff
#print axioms FKNGlobalDetPair.section_curve_identity
#print axioms FKNGlobalDetPair.lie_conjugate
#print axioms FKNGlobalDetPair.lie_blocks
#print axioms FKNGlobalDetPair.infinitesimal_conjugacy
#print axioms FKNGlobalDetPair.preserves_coordinate_pair
#print axioms FKNGlobalDetPair.pairImage_preserved
#print axioms FKNGlobalDetPair.planeAction_mul
#print axioms FKNGlobalDetPair.map_planeAction_mul
#print axioms FKNGlobalDetPair.presentation_pair_unique

/-! ## FKNGlobalRealNormalForms -/
#print axioms FKNGlobalRealNormalForms.symmetricLine_isSymm
#print axioms FKNGlobalRealNormalForms.symmetricPolynomial_eval_real
#print axioms FKNGlobalRealNormalForms.symmetricPolynomial_eval_I
#print axioms FKNGlobalRealNormalForms.split_graph_interpolation
#print axioms FKNGlobalRealNormalForms.level_polynomialOnShears
#print axioms FKNGlobalRealNormalForms.split_identity_complexification
#print axioms FKNGlobalRealNormalForms.split_complex_frame_identity
#print axioms FKNGlobalRealNormalForms.orientation_imaginary_identity
#print axioms FKNGlobalRealNormalForms.ordered_imaginary_identity
#print axioms FKNGlobalRealNormalForms.exchanged_ordered_complex_identity
#print axioms FKNGlobalRealNormalForms.global_real_normal_forms
#print axioms FKNGlobalRealNormalForms.zero_iff_of_nonzero_scalars
#print axioms FKNGlobalRealNormalForms.complex_graph_lagrangian
#print axioms FKNGlobalRealNormalForms.real_level_graph_zero_iff
#print axioms FKNGlobalRealNormalForms.real_incidence_graph_zero_iff
#print axioms FKNGlobalRealNormalForms.global_real_normal_forms_with_graphs

/-! ## FKNGraphCurvature -/
#print axioms FKNGraphCurvature.contDiffAt_evaluated_iteratedFDeriv
#print axioms FKNGraphCurvature.fderiv_evaluated_iteratedFDeriv
#print axioms FKNGraphCurvature.second_evaluated_iteratedFDeriv
#print axioms FKNGraphCurvature.solutionHessian_isSymm
#print axioms FKNGraphCurvature.solutionThird_symmetric
#print axioms FKNGraphCurvature.solutionFourth_symmetric
#print axioms FKNGraphCurvature.hessian_metricFirst
#print axioms FKNGraphCurvature.hessian_metricSecond
#print axioms FKNGraphCurvature.metricFirst_congr
#print axioms FKNGraphCurvature.metricSecond_congr
#print axioms FKNGraphCurvature.metricRiemann_congr
#print axioms FKNGraphCurvature.inverse_adjugate_of_det_one
#print axioms FKNGraphCurvature.determinantMetric_eventuallyEq
#print axioms FKNGraphCurvature.metricRiemann_hessian
#print axioms FKNGraphCurvature.determinant_metricRiemann
#print axioms FKNGraphCurvature.lagrangianGraphCurvature
#print axioms FKNGraphCurvature.analytic_determinant_nonflat

/-! ## FKNHermitianInertia -/
#print axioms FKNHermitianInertia.positiveCount_neg
#print axioms FKNHermitianInertia.negativeCount_neg
#print axioms FKNHermitianInertia.counts_add
#print axioms FKNHermitianInertia.realValue_congruence
#print axioms FKNHermitianInertia.realValue_signDiagonal
#print axioms FKNHermitianInertia.realValue_positive_support
#print axioms FKNHermitianInertia.positive_support_eq_zero
#print axioms FKNHermitianInertia.realValue_nonpos
#print axioms FKNHermitianInertia.positiveCount_le_of_congruence
#print axioms FKNHermitianInertia.isSign_neg
#print axioms FKNHermitianInertia.signDiagonal_neg
#print axioms FKNHermitianInertia.signDiagonal_congruence_inertia
#print axioms FKNHermitianInertia.signature_congruence_unique
#print axioms FKNHermitianInertia.signature_congruence
#print axioms FKNHermitianInertia.signature_negative_congruence
#print axioms FKNHermitianInertia.conjugateMatrix_conjTranspose
#print axioms FKNHermitianInertia.conjugateMatrix_signDiagonal
#print axioms FKNHermitianInertia.conjugateMatrix_isUnit
#print axioms FKNHermitianInertia.conjugate_signature_normalization
#print axioms FKNHermitianInertia.signature_negative_conjugate_congruence
#print axioms FKNHermitianInertia.normalized_frame_inertia_unique
#print axioms FKNHermitianInertia.hermitianGram_conjugateFrame
#print axioms FKNHermitianInertia.conjugate_normalized_frame_inertia
#print axioms FKNHermitianInertia.firstReference_inertia_unique
#print axioms FKNHermitianInertia.exchanged_reference_inertia
#print axioms FKNHermitianInertia.exchanged_second_frame_normalization
#print axioms FKNHermitianInertia.exists_normalized_reference_pair

/-! ## FKNHessianReconstruction -/
#print axioms FKNHessianReconstruction.symmetric_expansion
#print axioms FKNHessianReconstruction.quartic_gauss_injective
#print axioms FKNHessianReconstruction.quadratic_matrix
#print axioms FKNHessianReconstruction.quadratic_factor
#print axioms FKNHessianReconstruction.ricci_apply
#print axioms FKNHessianReconstruction.model_apply
#print axioms FKNHessianReconstruction.model_symmetric
#print axioms FKNHessianReconstruction.model_quartic
#print axioms FKNHessianReconstruction.model_gauss
#print axioms FKNHessianReconstruction.hessian_reconstruction_of_factor
#print axioms FKNHessianReconstruction.hessian_reconstruction
#print axioms FKNHessianReconstruction.hessian_decomposition_converse
#print axioms FKNHessianReconstruction.symbol_injective
#print axioms FKNHessianReconstruction.hessian_decomposition_unique
#print axioms FKNHessianReconstruction.gtFormalTest_hessian_decomposition


/-! ## FKNRealOrbitClassification -/
#print axioms FKNRealOrbitClassification.card_realDetOrbit_even
#print axioms FKNRealOrbitClassification.card_realDetOrbit_odd
#print axioms FKNRealOrbitClassification.canonical_graph_iff
#print axioms FKNRealOrbitClassification.zeroTransport_trans
#print axioms FKNRealOrbitClassification.zeroTransport_symm
#print axioms FKNRealOrbitClassification.realEquivalent_symm
#print axioms FKNRealOrbitClassification.split_sign_separation
#print axioms FKNRealOrbitClassification.split_conjugate_separation
#print axioms FKNRealOrbitClassification.canonical_orbit_unique
#print axioms FKNRealOrbitClassification.real_det_orbit_exists_with_graphs
#print axioms FKNRealOrbitClassification.real_det_orbit_classification
#print axioms FKNRealOrbitClassification.real_det_orbit_classification_with_graphs
#print axioms FKNRealOrbitClassification.canonical_presentation_exists

/-! ## FKNExplicitRealFormSolutions -/
#print axioms FKNExplicitRealFormSolutions.splitPos_analytic_nonflat
#print axioms FKNExplicitRealFormSolutions.coordinate_fderiv
#print axioms FKNExplicitRealFormSolutions.hessian_entry
#print axioms FKNExplicitRealFormSolutions.square_hessian
#print axioms FKNExplicitRealFormSolutions.reflectedSigns_isSign
#print axioms FKNExplicitRealFormSolutions.negativePotential_analyticAt
#print axioms FKNExplicitRealFormSolutions.negativePotential_hessian
#print axioms FKNExplicitRealFormSolutions.negativePotential_hessian_mul
#print axioms FKNExplicitRealFormSolutions.negativePotential_det
#print axioms FKNExplicitRealFormSolutions.negativePotential_hessian_zero
#print axioms FKNExplicitRealFormSolutions.inverse_negative_adjugate
#print axioms FKNExplicitRealFormSolutions.negativeMetric_eventuallyEq
#print axioms FKNExplicitRealFormSolutions.signDiagonal_inv
#print axioms FKNExplicitRealFormSolutions.metricRiemann_signed_hessian
#print axioms FKNExplicitRealFormSolutions.negativePotential_third_zero
#print axioms FKNExplicitRealFormSolutions.witnessT_eq_signedCubic
#print axioms FKNExplicitRealFormSolutions.scaled_signedCubic_not_ricciType
#print axioms FKNExplicitRealFormSolutions.negativePotential_nonflat
#print axioms FKNExplicitRealFormSolutions.splitNeg_analytic_nonflat
#print axioms FKNExplicitRealFormSolutions.conjugatePotential_analyticAt
#print axioms FKNExplicitRealFormSolutions.conjugatePotential_hessian
#print axioms FKNExplicitRealFormSolutions.conjugatePotential_hessian_zero
#print axioms FKNExplicitRealFormSolutions.conjugateMatrix_blocks
#print axioms FKNExplicitRealFormSolutions.conjugateMatrix_det
#print axioms FKNExplicitRealFormSolutions.conjugatePotential_solution
#print axioms FKNExplicitRealFormSolutions.conjForm_updateRow
#print axioms FKNExplicitRealFormSolutions.conjForm_entry_deriv
#print axioms FKNExplicitRealFormSolutions.adjugate_eq_det_smul_inv
#print axioms FKNExplicitRealFormSolutions.adjugate_block_diagonal
#print axioms FKNExplicitRealFormSolutions.radius_pos
#print axioms FKNExplicitRealFormSolutions.conjugateSymbol_entry_deriv
#print axioms FKNExplicitRealFormSolutions.sigMatrix_entry
#print axioms FKNExplicitRealFormSolutions.conjugateSymbol_eq
#print axioms FKNExplicitRealFormSolutions.conjugateMetric_eq
#print axioms FKNExplicitRealFormSolutions.conjugateMetric_zero
#print axioms FKNExplicitRealFormSolutions.conjugateMetric_nondegenerate
#print axioms FKNExplicitRealFormSolutions.inverse_fderiv
#print axioms FKNExplicitRealFormSolutions.reciprocalRadius_analyticAt
#print axioms FKNExplicitRealFormSolutions.reciprocalRadius_fderiv
#print axioms FKNExplicitRealFormSolutions.reciprocalRadius_first_zero
#print axioms FKNExplicitRealFormSolutions.reciprocalRadius_second_zero
#print axioms FKNExplicitRealFormSolutions.conjugateMetric_first_zero
#print axioms FKNExplicitRealFormSolutions.conjugateMetric_second_zero
#print axioms FKNExplicitRealFormSolutions.conjugateMetric_riemann
#print axioms FKNExplicitRealFormSolutions.conjugatePotential_nonflat
#print axioms FKNExplicitRealFormSolutions.realOrbitMetric_conjugate
#print axioms FKNExplicitRealFormSolutions.real_orbit_analytic_nonflat

/-! ## FKNSecondJetProlongation -/
#print axioms FKNSecondJetProlongation.curryL_apply
#print axioms FKNSecondJetProlongation.bil2_apply
#print axioms FKNSecondJetProlongation.slice4_apply
#print axioms FKNSecondJetProlongation.sliceFamily_apply
#print axioms FKNSecondJetProlongation.gradMatrix_apply
#print axioms FKNSecondJetProlongation.trace_gradMatrix_mul
#print axioms FKNSecondJetProlongation.trace_symbolMat_mul
#print axioms FKNSecondJetProlongation.symbolMat_zero
#print axioms FKNSecondJetProlongation.of_isSymm
#print axioms FKNSecondJetProlongation.mvalSymbol_apply
#print axioms FKNSecondJetProlongation.coefCLM_apply
#print axioms FKNSecondJetProlongation.symbolMat_eq_sum
#print axioms FKNSecondJetProlongation.coefFam_apply
#print axioms FKNSecondJetProlongation.coefFam_zero
#print axioms FKNSecondJetProlongation.contDiff_coefFam
#print axioms FKNSecondJetProlongation.symPair_isSymm
#print axioms FKNSecondJetProlongation.hess_eq_of_pairs
#print axioms FKNSecondJetProlongation.coefCLM_one_injective
#print axioms FKNSecondJetProlongation.samp_apply
#print axioms FKNSecondJetProlongation.leftInv_spec
#print axioms FKNSecondJetProlongation.coeffT_zero
#print axioms FKNSecondJetProlongation.coeffProj_zero
#print axioms FKNSecondJetProlongation.residual_eq_zero_of_decomposable
#print axioms FKNSecondJetProlongation.contDiff_coeffT
#print axioms FKNSecondJetProlongation.eventually_isUnit_coeffT
#print axioms FKNSecondJetProlongation.residual_contDiffAt
#print axioms FKNSecondJetProlongation.fderiv_residual_inr
#print axioms FKNSecondJetProlongation.ricciCoeff_isSymm
#print axioms FKNSecondJetProlongation.model_of_residualLin_zero
#print axioms FKNSecondJetProlongation.ricciHessian_one
#print axioms FKNSecondJetProlongation.traceCube_of_residualLin_zero
#print axioms FKNSecondJetProlongation.trace_annihilator
#print axioms FKNSecondJetProlongation.trace_anticomm_mul
#print axioms FKNSecondJetProlongation.ricciFamily_eq_smul
#print axioms FKNSecondJetProlongation.family_eq_traceCube
#print axioms FKNSecondJetProlongation.diagUnit_tf
#print axioms FKNSecondJetProlongation.diagUnit_apply
#print axioms FKNSecondJetProlongation.secondProlongation_kernel

/-! ## FKNProlongationODE -/
#print axioms FKNProlongationODE.fderiv_fderiv_eq
#print axioms FKNProlongationODE.fderiv_iteratedFDeriv_eq
#print axioms FKNProlongationODE.differentiable_fderiv
#print axioms FKNProlongationODE.differentiable_iteratedFDeriv
#print axioms FKNProlongationODE.fderiv_jet2
#print axioms FKNProlongationODE.fderiv_jet3
#print axioms FKNProlongationODE.differentiable_jet2
#print axioms FKNProlongationODE.differentiable_jet3
#print axioms FKNProlongationODE.fderiv_jetState
#print axioms FKNProlongationODE.contDiff_jetState
#print axioms FKNProlongationODE.first_diff
#print axioms FKNProlongationODE.fderiv_Ψ1_inr
#print axioms FKNProlongationODE.second_diff
#print axioms FKNProlongationODE.contDiffAt_prod_clm
#print axioms FKNProlongationODE.contDiffAt_Ψ1
#print axioms FKNProlongationODE.symz_apply
#print axioms FKNProlongationODE.symz_of_isSym4
#print axioms FKNProlongationODE.isSym4_symz
#print axioms FKNProlongationODE.LopK_apply
#print axioms FKNProlongationODE.LopK_add
#print axioms FKNProlongationODE.LopK_smul
#print axioms FKNProlongationODE.isSym4_iteratedFDeriv
#print axioms FKNProlongationODE.jet_ode
#print axioms FKNProlongationODE.contDiffAt_Qop
#print axioms FKNProlongationODE.contDiffAt_Sol
#print axioms FKNProlongationODE.contDiffAt_jetField
#print axioms FKNProlongationODE.symz_symz
#print axioms FKNProlongationODE.exists_Qop_eq_id
#print axioms FKNProlongationODE.firstOrder_germ_unique_local
#print axioms FKNProlongationODE.germ_unique
#print axioms FKNProlongationODE.exists_contDiff_eventuallyEq
#print axioms FKNProlongationODE.jet2_eventuallyEq
#print axioms FKNProlongationODE.jetState_eq_of_eventuallyEq
#print axioms FKNProlongationODE.germ_unique_of_eventually
#print axioms FKNProlongationODE.jet2_zero_of_fderiv
#print axioms FKNProlongationODE.twoFlat_residual_eq_zero
#print axioms FKNProlongationODE.twoFlat_residual_contDiffAt
#print axioms FKNProlongationODE.twoFlat_kernel
#print axioms FKNProlongationODE.twoFlat_germ_unique
#print axioms FKNProlongationODE.twoFlat_eqOn
#print axioms FKNProlongationODE.twoFlatGraph_zero
#print axioms FKNProlongationODE.twoFlat_eq_zero
#print axioms FKNProlongationODE.TwoFlatGraph.congr
#print axioms FKNProlongationODE.twoFlat_exists_cubicParam
#print axioms FKNProlongationODE.jetState_eq_of_cubicParam
#print axioms FKNProlongationODE.twoFlat_germ_unique_of_cubicParam
#print axioms FKNProlongationODE.twoFlat_eqOn_of_cubicParam
#print axioms FKNProlongationODE.normalized_zero
#print axioms FKNProlongationODE.cubicParam_zero
#print axioms FKNProlongationODE.twoFlat_eq_zero_of_cubicParam_zero
#print axioms FKNProlongationODE.jetState_eq_threeJetState

/-! ## FKNModelComparison -/
#print axioms FKNModelComparison.chartComplete_iff
#print axioms FKNModelComparison.chart_reconstruction
#print axioms FKNModelComparison.finrank_symmTraceFree
#print axioms FKNModelComparison.projTraceFree_eq
#print axioms FKNModelComparison.standardTraceFreeChart_complete
#print axioms FKNModelComparison.graphLift_zero
#print axioms FKNModelComparison.graphLift_isSymm
#print axioms FKNModelComparison.trace_graphLift
#print axioms FKNModelComparison.pi_graphLift
#print axioms FKNModelComparison.hasFDerivAt_graphLift
#print axioms FKNModelComparison.fderiv_graph_symbolMat
#print axioms FKNModelComparison.exists_implicit_graph
#print axioms FKNModelComparison.contDiffAt_graphLift
#print axioms FKNModelComparison.graph_hessian_identity
#print axioms FKNModelComparison.normalized_of_definingFunction
#print axioms FKNModelComparison.twoFlatGraph_of_definingFunction
#print axioms FKNModelComparison.third_graph_identity
#print axioms FKNModelComparison.cubicParam_of_definingFunction
#print axioms FKNModelComparison.cayleyPosDef_smooth
#print axioms FKNModelComparison.cayleyNegDef_smooth
#print axioms FKNModelComparison.cayleyDef_smooth
#print axioms FKNModelComparison.cayleyDef_zero
#print axioms FKNModelComparison.cayleyPosDef_neg
#print axioms FKNModelComparison.cayleyNegDef_neg
#print axioms FKNModelComparison.cayleyDef_neg
#print axioms FKNModelComparison.cayleyDef_second_zero
#print axioms FKNModelComparison.real_decomposable_of_complex_gt
#print axioms FKNModelComparison.cubicParam_unique
#print axioms FKNModelComparison.twoFlat_existsUnique_cubicParam
#print axioms FKNModelComparison.e3Polar_one_eq_traceCubePolar
#print axioms FKNModelComparison.complex_cubic_of_real
#print axioms FKNModelComparison.gtFormalTest_cubic_parameter_zero
#print axioms FKNModelComparison.gtFormalTest_linearizes_germ
#print axioms FKNModelComparison.gtFormalTest_linearizes_standard

/-! ## FKNCayleyClassification -/
#print axioms FKNCayleyClassification.det_fderiv_one
#print axioms FKNCayleyClassification.det_fderiv
#print axioms FKNCayleyClassification.detPencil_smooth
#print axioms FKNCayleyClassification.detPencil_fderiv
#print axioms FKNCayleyClassification.detPencil_fderiv_zero
#print axioms FKNCayleyClassification.matrixInv_fderiv
#print axioms FKNCayleyClassification.det_second
#print axioms FKNCayleyClassification.detPencil_iteratedFDeriv
#print axioms FKNCayleyClassification.detPencil_second
#print axioms FKNCayleyClassification.detPencil_second_zero
#print axioms FKNCayleyClassification.det_third_one
#print axioms FKNCayleyClassification.detPencil_third_zero
#print axioms FKNCayleyClassification.detPencil_third_zero_traceFree
#print axioms FKNCayleyClassification.cayleyPosDef_fderiv_zero
#print axioms FKNCayleyClassification.cayleyNegDef_fderiv_zero
#print axioms FKNCayleyClassification.cayleyDef_fderiv_zero
#print axioms FKNCayleyClassification.cayleyDef_third_zero
#print axioms FKNCayleyClassification.cayleyDef_decomposable_near_zero
#print axioms FKNCayleyClassification.cayleyModelGraph_zero
#print axioms FKNCayleyClassification.cayleyModelGraph_smooth
#print axioms FKNCayleyClassification.cayleyModelGraph_solves
#print axioms FKNCayleyClassification.cayleyModelGraph_normalized
#print axioms FKNCayleyClassification.cayleyModelGraph_cubicParam
#print axioms FKNCayleyClassification.cayleyModelGraph_twoFlat
#print axioms FKNCayleyClassification.cayleyModelGraph_solves_pos
#print axioms FKNCayleyClassification.cayleyModelGraph_solves_neg
#print axioms FKNCayleyClassification.twoFlat_local_classification
#print axioms FKNCayleyClassification.twoFlat_local_trichotomy
#print axioms FKNCayleyClassification.definingFunction_local_classification
#print axioms FKNCayleyClassification.definingFunction_local_classification_standard

/-! ## FKNSingleMapContinuation -/
#print axioms FKNSingleMapContinuation.entryAnalyticAt_iff
#print axioms FKNSingleMapContinuation.EntryAnalyticAt.const
#print axioms FKNSingleMapContinuation.entryAnalyticAt_id
#print axioms FKNSingleMapContinuation.EntryAnalyticAt.add
#print axioms FKNSingleMapContinuation.EntryAnalyticAt.mul
#print axioms FKNSingleMapContinuation.EntryAnalyticAt.det
#print axioms FKNSingleMapContinuation.EntryAnalyticAt.adjugate
#print axioms FKNSingleMapContinuation.EntryAnalyticAt.inv
#print axioms FKNSingleMapContinuation.EntryAnalyticAt.const_smul
#print axioms FKNSingleMapContinuation.EntryAnalyticAt.transpose
#print axioms FKNSingleMapContinuation.EntryAnalyticAt.trace
#print axioms FKNSingleMapContinuation.EntryAnalyticAt.sub
#print axioms FKNSingleMapContinuation.EntryAnalyticAt.comp
#print axioms FKNSingleMapContinuation.fromBlocks_symplectic_iff
#print axioms FKNSingleMapContinuation.SymplecticBlock.toMat_symplectic
#print axioms FKNSingleMapContinuation.SymplecticBlock.toMat_injective
#print axioms FKNSingleMapContinuation.SymplecticBlock.invMat_mul
#print axioms FKNSingleMapContinuation.SymplecticBlock.mul_invMat
#print axioms FKNSingleMapContinuation.SymplecticBlock.one_A
#print axioms FKNSingleMapContinuation.SymplecticBlock.one_B
#print axioms FKNSingleMapContinuation.SymplecticBlock.one_C
#print axioms FKNSingleMapContinuation.SymplecticBlock.one_D
#print axioms FKNSingleMapContinuation.SymplecticBlock.mul_A
#print axioms FKNSingleMapContinuation.SymplecticBlock.mul_B
#print axioms FKNSingleMapContinuation.SymplecticBlock.mul_C
#print axioms FKNSingleMapContinuation.SymplecticBlock.mul_D
#print axioms FKNSingleMapContinuation.SymplecticBlock.inv_A
#print axioms FKNSingleMapContinuation.SymplecticBlock.inv_B
#print axioms FKNSingleMapContinuation.SymplecticBlock.inv_C
#print axioms FKNSingleMapContinuation.SymplecticBlock.inv_D
#print axioms FKNSingleMapContinuation.SymplecticBlock.toMat_mul
#print axioms FKNSingleMapContinuation.SymplecticBlock.toMat_one
#print axioms FKNSingleMapContinuation.SymplecticBlock.toMat_inv
#print axioms FKNSingleMapContinuation.SymplecticBlock.inv_mul_cancel
#print axioms FKNSingleMapContinuation.SymplecticBlock.mul_inv_cancel
#print axioms FKNSingleMapContinuation.SymplecticBlock.mul_assoc
#print axioms FKNSingleMapContinuation.SymplecticBlock.one_mul
#print axioms FKNSingleMapContinuation.SymplecticBlock.mul_one
#print axioms FKNSingleMapContinuation.SymplecticBlock.frameAct_isotropic
#print axioms FKNSingleMapContinuation.SymplecticBlock.preserves_lagrangianFrame
#print axioms FKNSingleMapContinuation.finiteCoord_frameAct
#print axioms FKNSingleMapContinuation.mobiusMap_mul_denom
#print axioms FKNSingleMapContinuation.mobiusMap_isSymm
#print axioms FKNSingleMapContinuation.entryAnalyticAt_denom
#print axioms FKNSingleMapContinuation.entryAnalyticAt_numer
#print axioms FKNSingleMapContinuation.continuous_det_denom
#print axioms FKNSingleMapContinuation.mobiusDomain_isOpen
#print axioms FKNSingleMapContinuation.entryAnalyticAt_mobiusMap
#print axioms FKNSingleMapContinuation.mobiusMap_analyticAt
#print axioms FKNSingleMapContinuation.mobiusMap_analyticOnNhd
#print axioms FKNSingleMapContinuation.denom_mul
#print axioms FKNSingleMapContinuation.numer_mul
#print axioms FKNSingleMapContinuation.mem_mobiusDomain_mul_iff
#print axioms FKNSingleMapContinuation.mobiusMap_mul
#print axioms FKNSingleMapContinuation.mobiusMap_one
#print axioms FKNSingleMapContinuation.one_mem_mobiusDomain
#print axioms FKNSingleMapContinuation.mobiusMap_mem_domain_inv
#print axioms FKNSingleMapContinuation.mobiusMap_inv
#print axioms FKNSingleMapContinuation.mobiusMap_inv'
#print axioms FKNSingleMapContinuation.frameAct_shear
#print axioms FKNSingleMapContinuation.mobiusMap_shear
#print axioms FKNSingleMapContinuation.trace_mobiusMap_shear
#print axioms FKNSingleMapContinuation.mobiusMap_lowerShear
#print axioms FKNSingleMapContinuation.inverseCoord_shear_mobius
#print axioms FKNSingleMapContinuation.mobiusMap_congruence
#print axioms FKNSingleMapContinuation.mobiusMap_chartSwap
#print axioms FKNSingleMapContinuation.eqOn_of_eqOn_open
#print axioms FKNSingleMapContinuation.mobiusMap_eqOn_of_chart
#print axioms FKNSingleMapContinuation.analyticAt_graphLift
#print axioms FKNSingleMapContinuation.mobiusMap_eqOn_graph
#print axioms FKNSingleMapContinuation.analyticAt_pulledTraceSection
#print axioms FKNSingleMapContinuation.pulledTraceSection_one
#print axioms FKNSingleMapContinuation.projective_hyperplane_rigidity
#print axioms FKNSingleMapContinuation.graph_flat_of_open
#print axioms FKNSingleMapContinuation.eq_smul_one_of_commute_symm
#print axioms FKNSingleMapContinuation.symplectic_eq_sign_of_fix_open
#print axioms FKNSingleMapContinuation.mobiusMap_eq_of_eqOn_open
#print axioms FKNSingleMapContinuation.mobiusMap_eq_everywhere
#print axioms FKNSingleMapContinuation.single_map_continuation_connected
#print axioms FKNSingleMapContinuation.single_symplectic_map_of_locally_symplectic
#print axioms FKNSingleMapContinuation.global_model_continuation
#print axioms FKNSingleMapContinuation.global_trace_linearization_of_connected
#print axioms FKNSingleMapContinuation.analyticAt_cayleyDef
#print axioms FKNSingleMapContinuation.global_cayley_continuation_of_connected
#print axioms FKNSingleMapContinuation.global_pulledBack_continuation_of_connected
#print axioms FKNSingleMapContinuation.global_pulledBack_cayley_of_connected
#print axioms FKNSingleMapContinuation.gtFormalTest_linearizes_connected
#print axioms FKNSingleMapContinuation.Linfty_unique_symplectic
#print axioms FKNSingleMapContinuation.Linfty_order_chart_independent

/-! Resolve the printed public names exactly as Lean does; module aliases need
not appear as theorem entries when iterating the raw kernel environment. -/
run_cmd do
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : Lean.NameSet := {}
  for line in (← Lean.getFileMap).source.splitOn "\n" do
    if line.startsWith "#print axioms " then
      let written := (line.splitOn " ").getLast!
      let name ← Lean.resolveGlobalConstNoOverloadCore written.toName
      for dependency in ← Lean.collectAxioms name do
        unless permitted.contains dependency do
          throwError "FKN dependency check failed: {name} uses {dependency}"
      if seen.contains name then
        throwError "Duplicate FKN audit entry: {name}"
      seen := seen.insert name
  let checked := seen.toList.length
  if checked != 1418 then
    throwError "FKN dependency check covered {checked} declarations; expected 1418"
  Lean.logInfo m!"FKN dependency gate: {checked} public results satisfy the permitted set"

end IntegrableSystems.HeavenlyLattice.FKNAxiomAudit
