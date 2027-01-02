-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedLengthFailure

/-!
# Axiom Audit for `MarkedLengthFailure`

Checks the Lean kernel axioms of every headline theorem, body assembly theorem,
unconditional engine theorem, and compiled non-vacuous witness. Every declaration
must depend solely on Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) or no axioms.
-/

-- Headline Main Theorems (Theorems A--D) and Body Assemblies
#print axioms MarkedLengthFailure.theorem_A_comparable_measures
#print axioms MarkedLengthFailure.theorem_B_errors_of_both_signs
#print axioms MarkedLengthFailure.theorem_C_operator_gaps
#print axioms MarkedLengthFailure.theorem_D_isometry_tests
#print axioms MarkedLengthFailure.thm_R193_relativemass
#print axioms MarkedLengthFailure.thm_R213_strictfraction

-- Pointwise Algebraic, Hyperbolic, and Coercivity Engines (Basic.lean)
#print axioms MarkedLengthFailure.sub_one_sub_log_nonneg
#print axioms MarkedLengthFailure.sub_one_sub_log_eq_zero_iff
#print axioms MarkedLengthFailure.inv_sq_sub_one_add_two_log_ge
#print axioms MarkedLengthFailure.large_J_le_mul_entropy
#print axioms MarkedLengthFailure.one_add_J_le_three_sub
#print axioms MarkedLengthFailure.pointwiseCost_nonneg
#print axioms MarkedLengthFailure.sum_inv_sub_one_sq_le_pointwiseCost
#print axioms MarkedLengthFailure.large_det_le_pointwiseCost
#print axioms MarkedLengthFailure.cosh_mul_cosh_ge_sq_half_diff
#print axioms MarkedLengthFailure.prod_cosh_ge_sq_half_spread
#print axioms MarkedLengthFailure.self_le_sinh_nonneg
#print axioms MarkedLengthFailure.cosh_sq_sub_one_ge_sq
#print axioms MarkedLengthFailure.am_gm_inv_sqrt_speed
#print axioms MarkedLengthFailure.signed_mean_Q_lower
#print axioms MarkedLengthFailure.gaussianFactor_pos
#print axioms MarkedLengthFailure.gaussianFactor_le_one
#print axioms MarkedLengthFailure.gaussianFactor_eq_one_iff
#print axioms MarkedLengthFailure.gaussianSqDist_nonneg
#print axioms MarkedLengthFailure.gaussianSqDist_eq_zero_iff
#print axioms MarkedLengthFailure.gaussianSqDist_le_sum_sq
#print axioms MarkedLengthFailure.gaussianSqDist_ge_of_large_sv
#print axioms MarkedLengthFailure.log_cosh_nonneg
#print axioms MarkedLengthFailure.log_cosh_eq_zero_iff
#print axioms MarkedLengthFailure.log_cosh_convexOn
#print axioms MarkedLengthFailure.four_loop_log_cosh_bound
#print axioms MarkedLengthFailure.opposite_hinge_sq_bound
#print axioms MarkedLengthFailure.norm_sq_eq_linear_add_sq
#print axioms MarkedLengthFailure.norm_le_linear_add_half_sq

-- Measure-Theoretic, Multiscale, and BV Subinterval Engines (MeasureEngines.lean)
#print axioms MarkedLengthFailure.large_sphere_markov_and_moments
#print axioms MarkedLengthFailure.linear_recurrence_telescope
#print axioms MarkedLengthFailure.dyadic_scale_contradiction
#print axioms MarkedLengthFailure.speed_error_absorption
#print axioms MarkedLengthFailure.spread_gives_strict_gap
#print axioms MarkedLengthFailure.strict_fraction_of_spread_event
#print axioms MarkedLengthFailure.balanced_flux_both_signs
#print axioms MarkedLengthFailure.truncation_overlap_integral
#print axioms MarkedLengthFailure.setIntegral_Icc_eq_sum_subintervals
#print axioms MarkedLengthFailure.bv_pigeonhole_subinterval
#print axioms MarkedLengthFailure.mean_stretch_jensen_lower
#print axioms MarkedLengthFailure.mean_stretch_upper_from_l2

-- Hilbert-Space Operator, Variational Green, and Trace Engines (OperatorEngines.lean)
#print axioms MarkedLengthFailure.orthonormal_tendsto_inner_zero
#print axioms MarkedLengthFailure.compact_op_tendsto_zero_on_orthonormal
#print axioms MarkedLengthFailure.essential_norm_ge_of_orthonormal
#print axioms MarkedLengthFailure.calderon_transference_norm_bound
#print axioms MarkedLengthFailure.semidefinite_zero_diag_eq_zero
#print axioms MarkedLengthFailure.operator_kernel_zero_diag_eq_zero
#print axioms MarkedLengthFailure.variational_green_order_iff
#print axioms MarkedLengthFailure.frobenius_sq_eq_trace
#print axioms MarkedLengthFailure.trace_transpose_mul_self_nonneg
#print axioms MarkedLengthFailure.trace_transpose_mul_self_eq_zero_iff
#print axioms MarkedLengthFailure.dual_frame_gram_identity
#print axioms MarkedLengthFailure.dual_frame_trace_identity
#print axioms MarkedLengthFailure.high_freq_trace_forces_orthonormal

-- Metric, Busemann, Shell, and Angle Rigidity Engines (RigidityTests.lean)
#print axioms MarkedLengthFailure.four_loops_busemann_hinge_bound
#print axioms MarkedLengthFailure.four_loops_asymptotic_rigidity
#print axioms MarkedLengthFailure.one_translate_one_sided_forces_zero
#print axioms MarkedLengthFailure.antipode_extrema_sum_nonneg
#print axioms MarkedLengthFailure.antipode_extrema_sum_upper
#print axioms MarkedLengthFailure.one_angle_small_error_forces_small_diam
#print axioms MarkedLengthFailure.geometric_shell_sum_le
#print axioms MarkedLengthFailure.scalar_deficit_uniform_corollary
#print axioms MarkedLengthFailure.scalar_deficit_local_shell_extraction
#print axioms MarkedLengthFailure.scalar_deficit_small_forces_small_diam

-- Compiled Non-Vacuous Witnesses (Witnesses.lean)
#print axioms MarkedLengthFailure.one_le_arcosh_two
#print axioms MarkedLengthFailure.witness_l2_identity_far_from_compact
#print axioms MarkedLengthFailure.witness_pointwiseCost_pos
#print axioms MarkedLengthFailure.witness_gaussianSqDist_pos
