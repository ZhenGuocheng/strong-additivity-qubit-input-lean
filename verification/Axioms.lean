import StrongAdditivity
import Lean.Util.CollectAxioms

/-!
Audit every imported declaration belonging to this project, including auxiliary
definitions. A theorem with explicit hypotheses still has those hypotheses,
even if its only foundational axioms are the three standard ones.
-/

open Lean StrongAdditivity

set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  -- Separate modules can generate the same equation or congruence lemma.
  -- Count each name once, while inspecting every module entry.
  let mut names : NameSet := {}
  let mut entries : Nat := 0
  let mut proofs : Nat := 0
  let mut files : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`StrongAdditivity).isPrefixOf mod do continue
    files := files + 1
    for c in data.constants do
      entries := entries + 1
      unless names.contains c.name do
        names := names.insert c.name
        if c.isTheorem && !c.name.isInternal then proofs := proofs + 1
      for ax in ← collectAxioms c.name do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {c.name} ({mod})"
  if proofs == 0 then throwError "No project theorems found"
  logInfo m!"Checked {names.size} distinct declarations in {files} modules ({entries} entries)."
  logInfo m!"The total includes {proofs} distinct non-internal theorem names."

#print axioms entropy_spectral
#print axioms roof_attained
#print axioms EF_le_of_tests
#print axioms strong_of_pure
#print axioms EF_subadditive
#print axioms EF_add_of_strong
#check strong_of_pure
#check EF_add_of_strong
#print axioms strong_rank_one
#print axioms strong_upper_one
#print axioms msw
#print axioms kl_bound
#print axioms strong_rank_two_of_scalar
#print axioms qubit_minimum_of_scalar
#print axioms necessary_pure
#print axioms necessary_mixed
#print axioms fixedChi_on_support
#check qubit_minimum_of_scalar
#check low_output_minimum
#print TwoBlockEstimate
#print UpperTwoPure

#print axioms compress_witness
#print axioms qubit_iff_schmidt_two
#print axioms failure_dimensions
#print axioms failure_choi
#print axioms EC_limit
#print axioms EC_correlated_eligible
#print axioms EC_eligible
#print axioms chi_attained
#print axioms chi_superadd
#print axioms capacity_limit
#print axioms qubit_communication
#print axioms low_output_communication
#check failure_choi
#check EC_correlated
#check StrongChannel.communication

#print axioms G_branch
#print axioms blockCost_real
#print axioms J₀_eq
#print axioms twoBlock_iff_matrix
#print axioms scalarDominance_diagonal
#print axioms uniform_blocks
#print axioms truncate_distance
#print axioms dominance_of_approx
#print MatrixTwoBlock
#check dominance_of_approx

#print axioms pad_square
#print axioms dominance_of_square
#print axioms fixed_statistics
#print axioms fixed_diagonal
#print axioms edge_ensemble
#print axioms strong_on_edges
#print axioms EdgeWeights.split_retained
#print axioms strong_scaled_of_six
#print axioms diagonal_ensemble
#print axioms entropy_of_moments
#print axioms signed_phase_minimum
#print axioms scaled_from_comparisons
#check fixed_statistics
#check scaled_from_comparisons
#print SixBlockEstimate
#print SixConcavity

#print axioms deriv_cfc_positive
#print axioms deriv_g_velocity
#print axioms log_diff_bounds
#print axioms spectralEnergy_le
#print axioms gram_hessian_le
#print axioms compare_curves
#print axioms shifted_phase
#print axioms segment_concave
#print axioms six_concavity
#print axioms scaled_of_blocks
#check gain_concave
#check scaled_of_blocks

#print axioms classify_support
#print axioms thin_factor
#print axioms local_classification
#print axioms EF_local
#print axioms pureBound_local
#print axioms scaled_support
#print axioms pure_scaled
#print axioms upper_two_of_cases
#check local_classification
#print OneSmallPure
#print CrossPure
#check upper_two_of_cases

#print axioms register_joint
#print axioms register_retained
#print axioms fixed_marginal
#print axioms ent_corner
#print axioms corner_roof
#print axioms encode_cross
#print axioms cross_of_six
#print axioms upper_two_reduction
#check upper_two_reduction

#print axioms polar_right
#print axioms gram_effect
#print axioms unitary_spectral
#print axioms two_row_alignment
#print axioms EF_phase_bound
#print axioms aligned_roof
#print axioms two_row_basis
#print axioms small_of_compression
#print axioms upper_two_of_compression
#print TwoRowCompression
#check upper_two_of_compression

#print axioms avg_log_diff
#print axioms logForm_antitone
#print axioms logForm_gap
#print axioms trace_taylor
#print axioms gamma_shift
#print axioms deriv_G_line
#print axioms gamma_relative
#print axioms common_reference
#print axioms deriv_blockGain
#print axioms defect_holder
#print axioms blockGain_taylor
#check defect_holder
#check blockGain_taylor
#check trace_taylor

#print axioms green_direction
#print axioms excess_step
#print axioms rapid_excess
#print axioms middle_scale
#print axioms local_green_bound
#print axioms middle_compressed_le
#print axioms sum_compressions
#print axioms BandControl.below
#print axioms BandControl.green
#print axioms rapid_of_band
#print axioms band_of_finite
#print axioms choose_band_cutoff
#check rapid_of_band
#check band_of_finite

#print axioms phaseComm_bound
#print axioms compression_test
#print axioms quadratic_loss
#print axioms PhaseBound.band
#print axioms rapid_of_phase
#print axioms LowerCurve.of_deriv
#print axioms quadratic_g
#print axioms mixGain_variation
#print axioms linkPenalty_variation
#print axioms rapid_of_link
#print axioms g_increment
#print axioms g_convex
#print axioms g_tensor
#print axioms linkPenalty_le
#print axioms phase_preserves
#print axioms phase_base
#check rapid_of_link
#check linkPenalty_variation
#check phase_base

#print axioms blockCost_step
#print axioms J₀_adj
#print axioms Matching.sumPairs_change
#print axioms objective_phase
#print axioms Regulation.penalty_phase
#print axioms Regulation.Peak.phaseBound
#print axioms Regulation.peak_tail
#print axioms gramFloor_near
#print axioms isCompact_gramDomain
#print axioms Regulation.unit_bound
#print axioms Regulation.score_le
#print axioms Regulation.near_peak_tails
#check Regulation.near_peak_tails

#print axioms gram_repair
#print axioms repair_blocks
#print axioms Regulation.Tails.repair
#print axioms objective_change
#print axioms Regulation.comparable_approx
#print axioms OrthogonalMap.regular_flag
#print axioms remove_flags
#print axioms near_diagonal_upper
#print axioms Regulation.remove_penalty
#print axioms scalar_of_cycle
#print axioms twoBlock_of_cycle
#print axioms sixBlock_of_cycle
#check Regulation.comparable_approx
#check twoBlock_of_cycle
#check sixBlock_of_cycle

#print axioms Regulation.samples_exist
#print axioms Regulation.Samples.fast_gap
#print axioms Regulation.score_tail
#print axioms Regulation.Samples.fast_cutoff
#print axioms Regulation.approximable_of_samples
#print axioms rowLink_gain
#print axioms Regulation.penalty_split
#print axioms Regulation.split_score
#print axioms Regulation.total_weight_le
#print axioms Regulation.first_abs
#print axioms Regulation.Samples.adaptive_power
#print axioms Regulation.Samples.first_rate
#print axioms Regulation.Samples.stationary
#check Regulation.Samples.stationary

#print axioms svd_exists
#print axioms SVDBasis.compress_trial
#print axioms logForm_relative
#print axioms cubic_trace
#print axioms trial_cubic
#print axioms trial_hessian
#print axioms log_slope_kernel
#print axioms SVDBasis.expansion
#print axioms twoCopy_zero
#print axioms cost_trial
#print axioms SVDBasis.moment_abs_exp
#print axioms kernel_integral
#print axioms SVDBasis.kernel_moment_integral
#check SVDBasis.expansion
#check SVDBasis.kernel_moment_integral

#print axioms G_combine_trial
#print axioms GainMap.expansion
#print axioms GainMap.quadratic_pair
#print axioms GainMap.profile_integral
#print axioms centered_direction
#print axioms GainMap.left_small
#print axioms logDiff_small
#print axioms labelOp_bound
#print axioms Respects.combine_act
#print axioms GainMap.right_velocity
#print axioms GainMap.left_velocity
#print axioms GramLowerBound.transfer
#print axioms Respects.right_gram
#print axioms Regulation.Samples.Cut.moderate_window
#print axioms GainMap.flux_change
#print axioms Regulation.area_upper
#print axioms GainMap.area_estimate
#check GainMap.area_estimate
#check Regulation.area_upper

#print axioms Regulation.negligible_difference
#print axioms pair_data
#print axioms six_data
#print axioms CycleData.component
#print axioms Actions.fit
#print axioms GainMap.Fit.left_change
#print axioms GainMap.Fit.right_change
#print axioms Comparison.weighted_error
#print axioms Regulation.model_cost
#print axioms Regulation.shifted_size
#print axioms Regulation.Samples.Probe.total_error
#print axioms Regulation.Samples.Probe.cancellation
#print axioms Regulation.Samples.Probe.fast_sum
#print axioms Regulation.Samples.Probe.fast_jump
#print axioms Regulation.Samples.Probe.row_jump
#print axioms Regulation.Samples.Probe.col_jump
#check Regulation.Samples.Probe.fast_sum
#check Regulation.Samples.Probe.fast_jump

#print axioms HS_linkBlock
#print axioms gram_transfer
#print axioms link_log_bound
#print axioms linkBlock_leftLog
#print axioms linkBlock_rightLog
#print axioms link_comm
#print axioms GainMap.dual_jump
#print axioms Regulation.Samples.fast_link
#print axioms Regulation.Samples.Probe.row_comm
#print axioms Regulation.Samples.Probe.col_comm
#check link_comm
#check Regulation.Samples.Probe.row_comm
#check Regulation.Samples.Probe.col_comm

#print axioms row_change_bound
#print axioms col_change_bound
#print axioms Wire.Same.left
#print axioms Wire.Same.right
#print axioms pair_cycle
#print axioms hex_cycle
#print axioms Regulation.Samples.single_pair
#print axioms Regulation.Samples.single_hex
#print axioms Regulation.Samples.single
#print axioms Regulation.Samples.Central.extend
#print axioms Regulation.Samples.Central.mutual
#print axioms Regulation.Samples.Compatible.probe
#print axioms Comparison.weighted_error_sq
#print axioms Regulation.Samples.Optimal.log_laws
#print axioms Regulation.Samples.Compatible.row_log
#print axioms Regulation.Samples.Compatible.col_log
#check Regulation.Samples.single
#check Regulation.Samples.Central.mutual
#check Regulation.Samples.Compatible.probe
#check Comparison.weighted_error_sq
#check Regulation.Samples.Optimal.log_laws
#check Regulation.Samples.Compatible.row_log
#check Regulation.Samples.Compatible.col_log

#print axioms binMask_norm
#print axioms gap_of_bins
#print axioms log_gap_tail
#print axioms logMask_norm
#print axioms transport_moment
#print axioms SquareFrame.cut_map
#print axioms SquareFrame.cut_error
#print axioms DecayScale.exp_fast
#print axioms Wire.derivative_truncate
#print axioms Wire.Same.log
#print axioms Regulation.Samples.derived
#print axioms Regulation.Samples.Compatible.derivative
#check logMask_norm
#check SquareFrame.cut_error
#check Wire.derivative_truncate
#check Regulation.Samples.Compatible.derivative

#print axioms log_root_bound
#print axioms ip_double
#print axioms root_trace
#print axioms root_seq
#print axioms Bridge.source_adj_L
#print axioms Bridge.source_adj_R
#print axioms Regulation.Samples.Central.root_left
#print axioms Regulation.Samples.Central.root_right
#print axioms Regulation.Samples.row_root
#print axioms Regulation.Samples.col_root
#check root_trace
#check Regulation.Samples.Central.root_left
#check Regulation.Samples.row_root
#check Regulation.Samples.col_root

#print axioms root_exponential
#print axioms exp_comm_bound
#print axioms LogBound.comm_weighted
#print axioms LogLink.step
#print axioms polar_right_seq
#print axioms Regulation.Samples.Hypotheses.col_rel
#print axioms Regulation.Samples.Compatible.unit_col
#print axioms Regulation.Samples.UnitTransport.central
#print axioms Regulation.Samples.UnitTransport.loop
#check root_exponential
#check LogLink.step
#check Regulation.Samples.Compatible.unit_col
#check Regulation.Samples.UnitTransport.loop

#print axioms Regulation.Samples.Paired.root
#print axioms Regulation.Samples.Paired.comm
#print axioms Regulation.Samples.Paired.transport
#print axioms Regulation.Samples.Hypotheses.row_pair
#print axioms Regulation.Samples.Hypotheses.col_pair
#print axioms Regulation.Samples.Generated.controlled
#print axioms Regulation.Samples.Generated.comm
#print axioms Regulation.Samples.RootPath.step
#print axioms Regulation.Samples.Hypotheses.reach
#print axioms Regulation.Samples.Hypotheses.path_image
#check Regulation.Samples.Paired.comm
#check Regulation.Samples.Generated.comm
#check Regulation.Samples.Hypotheses.path_image

#print axioms Gauge.score
#print axioms joint_frame
#print axioms cut_sum
#print axioms pinching_exists
#print axioms fast_pinching
#print axioms DecayScale.AlmostFamily.round_one
#print axioms DecayScale.AlmostFamily.simultaneous
#print axioms Regulation.Samples.Hypotheses.product_diagonal
#print axioms Regulation.Samples.Hypotheses.diagonal_limit
#print axioms CycleData.approximation
#print axioms pair_approx
#print axioms hexagon_approx
#print axioms two_block
#print axioms six_block
#print axioms two_block_matrix
#print axioms strong_rank_two
#print axioms EF_add_rank_two
#print axioms rank_two_cost
#print axioms rank_two_correlated
#print axioms qubit_roof
#print axioms qubit_minimum
#print axioms qubit_fixed
#print axioms qubit_capacity
#print axioms schmidt_number_bound
#print axioms six_bound
#print axioms cross_pure
#print axioms upper_of_two_rows
#check pinching_exists
#check DecayScale.AlmostFamily.simultaneous
#check Regulation.Samples.Hypotheses.diagonal_limit
#check two_block
#check six_block
#check two_block_matrix
#check strong_rank_two
#check qubit_minimum
#check EF_add_rank_two
#check rank_two_cost
#check rank_two_correlated
#check qubit_fixed
#check qubit_capacity
#check schmidt_number_bound
#check cross_pure
#check upper_of_two_rows
#print axioms Reflection.trace_poly
#print axioms Reflection.sum_limit
#print axioms Reflection.diff_sum
#print axioms Reflection.liftTrace_support
#print axioms Reflection.max_boundary_limit
#print axioms Reflection.pencil_max
#print axioms Reflection.half_plane_equality
#print axioms Reflection.cluster
#print axioms Reflection.trace_model
#print axioms Reflection.Touch.slope
#print axioms Reflection.line_equality
#check Reflection.Touch
#check Reflection.line_equality
#print axioms Reflection.common_equality
#print axioms Binary.positive_peak
#print axioms Binary.aligned_peak
#print axioms Binary.optimal_add
#print axioms Binary.pinch
#print axioms Binary.positive_diagonal
#print axioms Binary.scalar_dominates
#print axioms Binary.binary_bound
#check Binary.ScalarBound
#check Binary.binary_bound
#print axioms Bloch.rem_nonneg
#print axioms Bloch.correction_mono
#print axioms Bloch.omega_difference
#print axioms Bloch.response_bound
#print axioms Bloch.column_bound
#print axioms Bloch.hessian_bound
#print axioms Bloch.slope_strict
#print axioms Bloch.slope_le
#print axioms Bloch.Moves.grad
#print axioms Bloch.Path.variation
#print axioms Bloch.Path.curvature
#check Bloch.hessian_bound
#check Bloch.Path.curvature
#print axioms Bloch.gap_root
#print axioms Bloch.surplus_max
#print axioms Bloch.local_stationary
#print axioms Bloch.envelope_jet
#print axioms Bloch.concave_envelope
#print axioms Bloch.envelope_scale
#print axioms Bloch.scalar_envelope
#print axioms Bloch.separate_upper
#print axioms Bloch.binary_envelope
#print axioms Bloch.binary_increment
#print axioms Bloch.binary_initial
#print axioms Bloch.binary_stationary
#check Bloch.concave_envelope
#check Bloch.binary_increment
#check Bloch.binary_initial
#check Bloch.binary_stationary
#print axioms Columns.Peak.independent
#print axioms Columns.cut_level
#print axioms Columns.simplex_bound
#print axioms Columns.defect_midpoint
#print axioms Columns.face_remove
#print axioms Columns.defect_nonpos
#print axioms Columns.all_columns
#print axioms Columns.table_entropy
#print axioms two_row_compression
#print axioms small_pure
#print axioms upper_two_pure
#print axioms strong_upper_two
#print axioms strong_eligible
#check Columns.all_columns
#check TwoRowCompression
#check two_row_compression
#check UpperTwoPure
#check upper_two_pure
#check strong_upper_two
#check strong_eligible
#print axioms strong_at
#print axioms retained_two
#print axioms retained_two_kl
#print axioms eligible_channel
#print axioms corollary_two
#print axioms corollary_three
#print axioms corollary_four
#print axioms corollary_four_correlated
#print axioms fixed_with_mutual
#print axioms corollary_five_local
#print axioms corollary_five_fixed
#print axioms eligible_block_chi
#print axioms corollary_five
#print axioms pure_witness
#print axioms mixed_witness
#print axioms witness_supports
#print axioms witness_dimensions
#print axioms counterexample_dimensions
#print axioms counterexample_choi
#print axioms qutrit_witness
#print axioms qutrit_invertible
#print axioms postInput_matrix
#print axioms rank_one_input_product
#print axioms rank_one_input_exact
#print axioms qubit_input_reference
#print axioms qubit_reference_roof
#print axioms qubit_reference_minimum
#print axioms frame_ensemble
#print axioms copy_kl
#print axioms copied_example
#print axioms two_label_matrices
#print axioms log_two_gain
#check corollary_two
#check pure_witness
#check mixed_witness
#check counterexample_dimensions
#check qutrit_invertible
#check corollary_three
#check corollary_four
#check corollary_four_correlated
#check corollary_five_local
#check corollary_five_fixed
#check corollary_five
#check retained_two_kl
#check qubit_input_reference
#check log_two_gain
#print axioms traceNorm_shift
#print axioms not_breaking_of_npt
#print axioms Qutrit.first_orthogonal
#print axioms Qutrit.second_orthogonal
#print axioms Qutrit.alternating_rank
#print axioms Qutrit.scaled_rank
#print axioms Qutrit.second_space
#print axioms Qutrit.second_singular
#print axioms Qutrit.constant_rank
#print axioms Qutrit.cross_rank_one
#print axioms Qutrit.first_pair
#print axioms Qutrit.second_pair
#print axioms Qutrit.first_local
#print axioms Qutrit.second_local
#print axioms Qutrit.independence
#print axioms Qutrit.second_no_cross
#print axioms Qutrit.first_strong
#print axioms Qutrit.second_strong
#print axioms Qutrit.equal_weights
#print axioms Qutrit.unfiltered_entropy
#print axioms Qutrit.ent_12
#print axioms Qutrit.ent_13
#print axioms Qutrit.variable_entanglement
#print axioms Qutrit.schur_diagonals
#print axioms Qutrit.first_npt
#print axioms Qutrit.second_minor
#print axioms Qutrit.second_complement_minor
#print axioms Qutrit.second_npt
#print axioms Qutrit.first_not_breaking
#print axioms Qutrit.second_not_breaking
#print axioms Qutrit.entangled_outputs
#print axioms Qutrit.first_environment_spectrum
#print axioms Qutrit.first_distance
#print axioms Qutrit.second_distance
#print axioms Qutrit.noise_exclusion
#print axioms Qutrit.minimum_equalities
#print axioms Qutrit.communication_equalities
#check Qutrit.independence
#check Qutrit.second_no_cross
#check Qutrit.variable_entanglement
#check Qutrit.first_not_breaking
#check Qutrit.second_not_breaking
#check Qutrit.first_distance
#check Qutrit.second_distance
#check Qutrit.communication_equalities
#print axioms RankSpace.upper_one_cross
#print axioms RankSpace.proper_image_cross
#print axioms reduced_of_full
#print axioms unitary_cross
#print axioms full_alternating
#print axioms reduced_classification
#print axioms support_classification
#print axioms six_block_matrix
#print axioms matrixEntropy_scaled_state
#print axioms ColumnSigns.gram
#print axioms gain_homogeneous
#print axioms gain_superadditive
#print axioms gain_concave_cone
#print axioms signed_max_moduli
#print axioms six_blocks
#print axioms six_blocks_row_phase
#print axioms SignExample.roots_M
#print axioms SignExample.roots_P
#print axioms SignExample.difference
#print axioms SignExample.strict
#print axioms SignExample.zero_diagonal
#print axioms SignExample.normalized
#print axioms SignExample.moduli
#print axioms SignExample.opposite
#print axioms SignExample.equality
#print axioms SignExample.all_positive_fails
#check support_classification
#check six_block_matrix
#check gain_concave_cone
#check signed_max_moduli
#check six_blocks
#check SignExample.difference
#check SignExample.all_positive_fails
#print axioms coherent_coeff
#print axioms schmidtMate_coord
#print axioms schmidtMate_conjugate
#print axioms schmidtMate_inner
#print axioms schmidtMate_inverse
#print axioms projection_shrinks
#print axioms contraction_eigenvalue
#print axioms RankThree.state_definition
#print axioms RankThree.symmetric_support
#print axioms RankThree.marginal_BDF
#print axioms RankThree.weight_term
#print axioms RankThree.sum_contributions
#print axioms RankThree.no_other_term
#print axioms RankThree.marginal_BE
#print axioms RankThree.marginal_DF
#print axioms RankThree.marginal_BD
#print axioms RankThree.rank_three
#print axioms RankThree.entropy_BD
#print axioms RankThree.bell_mate
#print axioms RankThree.bell_decomposition
#print axioms RankThree.bell_coeff
#print axioms RankThree.bell_measurement
#print axioms RankThree.bell_average
#print axioms RankThree.projection_identity
#print axioms RankThree.contraction_bound
#print axioms RankThree.spectrum_bound
#print axioms RankThree.endpoint_mate
#print axioms RankThree.contraction_attained
#print axioms RankThree.endpoint_entropy
#print axioms RankThree.entropy_gap
#print axioms RankThree.entropy_gap_pos
#print axioms RankThree.minimum_BE
#print axioms RankThree.formation_lower
#print axioms RankThree.minimum_excess
#print axioms RankThree.retained_fails
#print axioms RankThree.minimum_fails
#print axioms RankThree.pauli_eigen
#print axioms RankThree.pauli_expansion
#print axioms RankThree.pauli_projector
#print axioms RankThree.product_decomposition
#print axioms RankThree.formation_DF
#print axioms RankThree.upper_rank_BE
#print axioms RankThree.strong_bound
#print axioms RankThree.counterexample
#check schmidtMate_inner
#check RankThree.state_definition
#check RankThree.bell_measurement
#check RankThree.projection_identity
#check RankThree.minimum_BE
#check RankThree.minimum_excess
#check RankThree.product_decomposition
#check RankThree.counterexample
#print axioms Frequency.power_diag
#print axioms Frequency.flow_unit
#print axioms Frequency.deriv_flow
#print axioms Frequency.weighted_gap
#print axioms Frequency.power_gap
#print axioms Frequency.flow_gap
#print axioms Frequency.path_deriv
#print axioms Frequency.interval_bound
#print axioms Frequency.waves_weighted
#print axioms Frequency.relative_diff
#print axioms Frequency.link_transport
#print axioms Frequency.powers_polar
#print axioms Frequency.col_change
#print axioms Frequency.coord_iff
#print axioms Regulation.Samples.LinkActions.compatible
#print axioms Regulation.Samples.UniformActions.choose
#print axioms Regulation.Samples.Compatible.row_frequency
#print axioms Regulation.Samples.Compatible.col_frequency
#print axioms Regulation.Samples.reverse_neighbor
#print axioms Regulation.Samples.propagator_eq
#print axioms Regulation.Samples.propagator_unit
#print axioms Regulation.Samples.propagator_reverse
#print axioms Regulation.Samples.LinkActions.transport
#print axioms Regulation.Samples.UniformActions.transport
#print axioms Regulation.Samples.uniform_transport
#check Frequency.interval_bound
#check Regulation.Samples.propagator_eq
#check Regulation.Samples.propagator_unit
#check Regulation.Samples.propagator_reverse
#check Regulation.Samples.LinkActions.transport
#check Regulation.Samples.UniformActions.transport
#check Regulation.Samples.uniform_transport
#print axioms IntegralProbe.scales
#print axioms IntegralProbe.row_form
#print axioms IntegralProbe.col_form
#print axioms IntegralProbe.row_unit
#print axioms IntegralProbe.col_unit
#print axioms IntegralProbe.row_ok
#print axioms IntegralProbe.col_ok
#print axioms IntegralProbe.weighted_sq
#print axioms IntegralProbe.density_mass
#print axioms IntegralProbe.root_mass
#print axioms IntegralProbe.penalty_tail
#print axioms IntegralProbe.ordered_lower
#print axioms IntegralProbe.probe_mass
#print axioms IntegralProbe.test_integrable
#print axioms IntegralProbe.exact_integrate
#print axioms IntegralProbe.product_integral
#print axioms IntegralProbe.fee_identity
#print axioms IntegralProbe.test_identity
#print axioms IntegralProbe.comparison
#print axioms IntegralProbe.slack_exists
#print axioms IntegralProbe.Slack.control
#print axioms IntegralProbe.test_fast
#print axioms IntegralProbe.average_exact
#print axioms IntegralProbe.average_mass
#print axioms IntegralProbe.split
#print axioms IntegralProbe.dominated
#print axioms IntegralProbe.near
#print axioms IntegralProbe.shares
#print axioms IntegralProbe.Maximizing.adaptive
#print axioms IntegralProbe.scaled_mass
#print axioms IntegralProbe.truncations
#check IntegralProbe.objective
#check IntegralProbe.Maximizing
#check IntegralProbe.split
#check IntegralProbe.truncations
#check IntegralProbe.test_fast
#print axioms IntegralProbe.tests_exist
#print axioms IntegralProbe.Tests.extract_fast
#print axioms IntegralProbe.Tests.row_comm
#print axioms IntegralProbe.Tests.col_comm
#print axioms IntegralProbe.Maximizing.logs
#print axioms IntegralProbe.Maximizing.transport
#print axioms IntegralProbe.Maximizing.uniform_transport
#print axioms IntegralProbe.prescribed
#print axioms IntegralProbe.row_respects
#print axioms IntegralProbe.col_respects
#print axioms IntegralProbe.doubled_comm
#print axioms IntegralProbe.defect_eq
#print axioms IntegralProbe.row_square
#print axioms IntegralProbe.col_square
#print axioms IntegralProbe.continuous_logLeft
#print axioms IntegralProbe.continuous_rowSquare
#print axioms IntegralProbe.continuous_colSquare
#print axioms IntegralProbe.defect_integrable
#print axioms IntegralProbe.finite_row
#print axioms IntegralProbe.finite_col
#print axioms IntegralProbe.integral_bound
#print axioms IntegralProbe.Tests.row_integral
#print axioms IntegralProbe.Tests.col_integral
#print axioms IntegralProbe.Maximizing.probe
#print axioms IntegralProbe.Maximizing.uniform_probe
#print axioms IntegralProbe.average_change
#print axioms IntegralProbe.adjusted_change
#print axioms IntegralProbe.Repair.value_change
#print axioms IntegralProbe.Repair.maximizing
#print axioms IntegralProbe.Repair.probe
#print axioms IntegralProbe.Repair.uniform_probe
#print axioms IntegralProbe.Repair.uniform_transport
#check IntegralProbe.defect
#check IntegralProbe.Maximizing.probe
#check IntegralProbe.Maximizing.uniform_probe
#check IntegralProbe.Maximizing.uniform_transport
#check IntegralProbe.Repair.probe
#check IntegralProbe.Repair.uniform_probe
#check IntegralProbe.Repair.uniform_transport
#print axioms IntegralProbe.lower_on_interval
#print axioms IntegralProbe.lower_integral
#print axioms IntegralProbe.step_norm
#print axioms IntegralProbe.step_integrable
#print axioms IntegralProbe.gradient_nonneg
#print axioms IntegralProbe.gradient_pair
#print axioms IntegralProbe.link_variation
#print axioms IntegralProbe.side_link
#print axioms IntegralProbe.penalty_mono
#print axioms IntegralProbe.band_variation
#print axioms IntegralProbe.full_mean
#print axioms IntegralProbe.Flat.gain
#print axioms IntegralProbe.shear_bounds
#print axioms IntegralProbe.adj_row_lower
#print axioms IntegralProbe.adj_col_lower
#print axioms IntegralProbe.mean_probe
#print axioms IntegralProbe.Flat.pair
#print axioms IntegralProbe.Flat.adj_pair
#print axioms IntegralProbe.pressure_of_max
#print axioms IntegralProbe.Pressure.phase
#print axioms IntegralProbe.budget_exists
#print axioms IntegralProbe.Attains.pressure
#check IntegralProbe.gradient
#check IntegralProbe.link_variation
#check IntegralProbe.band_variation
#check IntegralProbe.Flat.gain
#check IntegralProbe.Attains.pressure
#check IntegralProbe.Pressure.phase
#print axioms IntegralProbe.gain_shift_lower
#print axioms IntegralProbe.gain_shift_upper
#print axioms IntegralProbe.ker_coefficient
#print axioms IntegralProbe.ker_pair_eq
#print axioms IntegralProbe.link_window
#print axioms IntegralProbe.kernel_link
#print axioms IntegralProbe.Pressure.row_kernel
#print axioms IntegralProbe.Pressure.col_kernel
#print axioms IntegralProbe.active_iso
#print axioms IntegralProbe.Attains.kernels
#print axioms IntegralProbe.SharedKernels.ranks
#print axioms IntegralProbe.G_spread
#print axioms IntegralProbe.reduce_one
#print axioms IntegralProbe.Aligned.probes
#print axioms IntegralProbe.Aligned.objective_eq
#print axioms IntegralProbe.Attains.remove_kernels
#print axioms IntegralProbe.objective_scale
#print axioms IntegralProbe.objective_cont
#print axioms IntegralProbe.attain_unit
#print axioms IntegralProbe.invertible_max
#check IntegralProbe.ker_coefficient
#check IntegralProbe.kernel_link
#check IntegralProbe.Attains.kernels
#check IntegralProbe.SharedKernels.factors
#check IntegralProbe.Attains.remove_kernels
#check IntegralProbe.invertible_max
#print axioms IntegralProbe.pinch_entropy
#print axioms IntegralProbe.row_gain_bound
#print axioms IntegralProbe.col_gain_bound
#print axioms IntegralProbe.pair_size
#print axioms IntegralProbe.penalty_size
#print axioms IntegralProbe.objective_close
#print axioms IntegralProbe.upper_exists
#print axioms IntegralProbe.best_majorant
#print axioms IntegralProbe.near_best
#print axioms IntegralProbe.approximate_max
#print axioms IntegralProbe.reciprocal_integral
#print axioms IntegralProbe.half_line
#print axioms IntegralProbe.weight_dilation
#print axioms IntegralProbe.gradient_half_line
#print axioms IntegralProbe.green_integral
#print axioms IntegralProbe.parallel_integrable
#print axioms IntegralProbe.core_nonneg
#print axioms IntegralProbe.core_mono
#print axioms IntegralProbe.core_growth
#print axioms IntegralProbe.green_fubini
#print axioms IntegralProbe.gradient_resolvent
#print axioms IntegralProbe.local_kernel_bound
#check IntegralProbe.objective_close
#check IntegralProbe.approximate_max
#check IntegralProbe.gradient_half_line
#check IntegralProbe.core_growth
#check IntegralProbe.gradient_resolvent
#print axioms IntegralProbe.compressed_kernel
#print axioms IntegralProbe.core_compressed_le
#print axioms IntegralProbe.profile_mass
#print axioms IntegralProbe.kernel_profile
#print axioms IntegralProbe.decay_mass
#print axioms IntegralProbe.decay_row
#print axioms IntegralProbe.block_quadratic
#print axioms IntegralProbe.split_mass
#print axioms IntegralProbe.schur_scalar
#print axioms IntegralProbe.schur_integral
#print axioms IntegralProbe.partition_bands
#print axioms IntegralProbe.gradient_bound
#check IntegralProbe.core_compressed_le
#check IntegralProbe.kernel_profile
#check IntegralProbe.decay_mass
#check IntegralProbe.schur_integral
#check IntegralProbe.gradient_bound
#print axioms IntegralProbe.green_pair_interval
#print axioms IntegralProbe.green_eigen_lower
#print axioms IntegralProbe.slab_log
#print axioms IntegralProbe.tau_bound
#print axioms IntegralProbe.active_exact
#print axioms IntegralProbe.minorant
#print axioms IntegralProbe.trace_log_lower
#print axioms IntegralProbe.support_slope
#print axioms IntegralProbe.trace_lipschitz
#print axioms IntegralProbe.tau_ac
#print axioms IntegralProbe.tau_derivative
#print axioms IntegralProbe.integrate_slope
#print axioms IntegralProbe.tau_slope
#print axioms IntegralProbe.exponential_tau
#print axioms IntegralProbe.exponential_tail
#print axioms IntegralProbe.Attains.tails
#print axioms IntegralProbe.small_power
#print axioms IntegralProbe.admissible_exists
#print axioms IntegralProbe.repair_contraction
#print axioms IntegralProbe.fixed_total
#print axioms IntegralProbe.repair_trace
#print axioms IntegralProbe.lift_total
#print axioms IntegralProbe.repair_sample
#print axioms IntegralProbe.samples_from_maxima
#check IntegralProbe.tau_bound
#check IntegralProbe.trace_log_lower
#check IntegralProbe.tau_derivative
#check IntegralProbe.exponential_tail
#check IntegralProbe.Attains.tails
#check IntegralProbe.repair_contraction
#check IntegralProbe.repair_trace
#check IntegralProbe.lift_total
#check IntegralProbe.samples_from_maxima
#print axioms IntegralProbe.Harmonic.sigmoid_substitution
#print axioms IntegralProbe.Harmonic.shift_convolution
#print axioms IntegralProbe.Harmonic.psi_convolution
#print axioms IntegralProbe.Harmonic.psi_sinh
#print axioms IntegralProbe.Harmonic.transform_beta
#print axioms IntegralProbe.Harmonic.betaProfile_integrable
#print axioms IntegralProbe.Harmonic.transform_bell
#print axioms IntegralProbe.Harmonic.transform_logistic
#print axioms IntegralProbe.Harmonic.transform_product
#print axioms IntegralProbe.Harmonic.shift_first
#print axioms IntegralProbe.Harmonic.first_second
#print axioms IntegralProbe.Harmonic.second_derivative
#print axioms IntegralProbe.Harmonic.psi_transform
#print axioms IntegralProbe.Harmonic.second_transform
#print axioms IntegralProbe.Harmonic.multipliers_lower
#print axioms IntegralProbe.Harmonic.psi_even
#print axioms IntegralProbe.Harmonic.second_even
#print axioms IntegralProbe.Harmonic.shift_balance
#print axioms IntegralProbe.Harmonic.psi_decay
#print axioms IntegralProbe.Harmonic.second_decay
#check IntegralProbe.Harmonic.shift_convolution
#check IntegralProbe.Harmonic.first_second
#check IntegralProbe.Harmonic.second_derivative
#check IntegralProbe.Harmonic.psi_transform
#check IntegralProbe.Harmonic.second_transform
#check IntegralProbe.Harmonic.multipliers_lower
#print axioms IntegralProbe.RelativeOrder.square
#print axioms IntegralProbe.RelativeOrder.norm
#print axioms IntegralProbe.log_difference
#print axioms IntegralProbe.derivative_entry
#print axioms IntegralProbe.differential_radial
#print axioms IntegralProbe.resolvent_expansion
#print axioms IntegralProbe.RelativeOrder.second
#print axioms IntegralProbe.differential_norm
#print axioms IntegralProbe.log_remainder
#print axioms IntegralProbe.taylor_quadratic
#print axioms IntegralProbe.twist_taylor
#print axioms IntegralProbe.tile_hs
#print axioms IntegralProbe.tile_norm
#print axioms IntegralProbe.label_cfc
#print axioms IntegralProbe.label_res
#print axioms IntegralProbe.entry_formula
#print axioms IntegralProbe.entry_shift
#print axioms IntegralProbe.entry_psi
#print axioms IntegralProbe.cross_relative
#print axioms IntegralProbe.right_cross
#print axioms IntegralProbe.gram_path
#print axioms IntegralProbe.Controlled.gram
#print axioms IntegralProbe.test_taylor
#print axioms IntegralProbe.off_taylor
#print axioms IntegralProbe.scaled_gap
#print axioms IntegralProbe.col_factor_entry
#print axioms IntegralProbe.row_derivative
#print axioms IntegralProbe.col_derivative
#print axioms IntegralProbe.first_variation
#print axioms IntegralProbe.derivative_formula
#print axioms IntegralProbe.derivatives
#print axioms IntegralProbe.lower_adjoint
#print axioms IntegralProbe.derivative_error
#check IntegralProbe.log_remainder
#check IntegralProbe.Controlled.gram
#check IntegralProbe.test_taylor
#check IntegralProbe.derivatives
#check IntegralProbe.lower_adjoint
#check IntegralProbe.derivative_error
#print axioms IntegralProbe.right_root_hs
#print axioms IntegralProbe.left_shear_hs
#print axioms IntegralProbe.change_shear
#print axioms IntegralProbe.reduce_row
#print axioms IntegralProbe.reduce_col
#print axioms IntegralProbe.reduced_hs
#print axioms IntegralProbe.bracket_control
#print axioms IntegralProbe.gain_lower
#print axioms IntegralProbe.window_control
#print axioms IntegralProbe.tile_reduced
#print axioms IntegralProbe.tile_residual_bound
#print axioms IntegralProbe.rect_integral
#print axioms IntegralProbe.window_cs
#print axioms IntegralProbe.rect_energy
#print axioms IntegralProbe.rect_square
#print axioms IntegralProbe.window_estimate
#print axioms IntegralProbe.window_average
#print axioms IntegralProbe.choose_step
#print axioms IntegralProbe.fast_arbitrary
#print axioms IntegralProbe.fast_average
#print axioms IntegralProbe.weighted_tile
#print axioms IntegralProbe.derivative_error_cont
#print axioms IntegralProbe.averaged_point
#print axioms IntegralProbe.window_orient
#print axioms IntegralProbe.probe_integrals
#print axioms IntegralProbe.local_moderate
#print axioms IntegralProbe.picked_comm
#print axioms IntegralProbe.smallcomm
#check IntegralProbe.tile_reduced
#check IntegralProbe.window_control
#check IntegralProbe.window_average
#check IntegralProbe.fast_average
#check IntegralProbe.averaged_point
#check IntegralProbe.smallcomm
#print axioms IntegralProbe.Harmonic.edge_bounds
#print axioms IntegralProbe.Harmonic.chi_smooth
#print axioms IntegralProbe.Harmonic.chi_deriv
#print axioms IntegralProbe.Harmonic.chi_second
#print axioms IntegralProbe.Harmonic.chi_range
#print axioms IntegralProbe.Harmonic.chi_inside
#print axioms IntegralProbe.Harmonic.chi_outside
#print axioms IntegralProbe.Harmonic.testWave_deriv
#print axioms IntegralProbe.Harmonic.testWave_second
#print axioms IntegralProbe.Harmonic.uniform_wave
#print axioms IntegralProbe.Harmonic.test_parts
#print axioms IntegralProbe.Harmonic.ratio_moment
#print axioms IntegralProbe.Harmonic.decay_moment
#print axioms IntegralProbe.Harmonic.lostWeight_bound
#print axioms IntegralProbe.Harmonic.cutoff_mass
#print axioms IntegralProbe.weight_bound
#print axioms IntegralProbe.uniform_transform
#print axioms IntegralProbe.weight_move
#print axioms IntegralProbe.translate_transform
#print axioms IntegralProbe.spectral_entry
#print axioms IntegralProbe.bracket_integral
#print axioms IntegralProbe.row_relative
#print axioms IntegralProbe.col_relative
#print axioms IntegralProbe.weightedV
#print axioms IntegralProbe.spectral_full
#print axioms IntegralProbe.cutoff_move
#print axioms IntegralProbe.cell_balance
#print axioms IntegralProbe.weighted_shift_sq
#print axioms IntegralProbe.cutoff_bound
#print axioms IntegralProbe.weighted_shift
#print axioms IntegralProbe.weighted_bracket
#print axioms IntegralProbe.integrable_wave_shift
#print axioms IntegralProbe.uncut_identity
#print axioms IntegralProbe.discarded_bound
#print axioms IntegralProbe.transfer_bound
#print axioms IntegralProbe.remove_windows
#print axioms IntegralProbe.moderate_tail
#print axioms IntegralProbe.transport_eq
#print axioms IntegralProbe.Maximizing.fourier_transport
#print axioms IntegralProbe.Maximizing.fourier_uniform
#print axioms IntegralProbe.bracket_exists
#print axioms IntegralProbe.Bracket.error
#print axioms IntegralProbe.Slice.floor
#print axioms IntegralProbe.Slice.grams
#print axioms IntegralProbe.Selection.rapid
#print axioms IntegralProbe.Selection.poly
#print axioms IntegralProbe.Selection.actions
#print axioms IntegralProbe.Selection.flow
#print axioms IntegralProbe.Selection.repaired
#print axioms IntegralProbe.Selection.probes
#print axioms IntegralProbe.Selection.estimates
#print axioms IntegralProbe.finite_estimates
#print axioms IntegralProbe.uniform_estimates
#check IntegralProbe.weightedV
#check IntegralProbe.weighted_shift_sq
#check IntegralProbe.transfer_bound
#check IntegralProbe.Maximizing.fourier_transport
#check IntegralProbe.Maximizing.fourier_uniform
#check IntegralProbe.uniform_estimates
#print axioms powers_root
#print axioms powers_map
#print axioms powers_add
#print axioms Regulation.Samples.frequencyBridge_L
#print axioms Regulation.Samples.Compatible.representatives
#print axioms IntegralProbe.relative_product
#print axioms IntegralProbe.relative_flow
#print axioms IntegralProbe.flow_compare
#print axioms Regulation.Samples.step_action
#print axioms Regulation.Samples.FrequencyPath.unit
#print axioms Regulation.Samples.FrequencyPath.reverse
#print axioms Regulation.Samples.FrequencyPath.shift
#print axioms Regulation.Samples.FrequencyPath.relative
#print axioms Regulation.Samples.FrequencyPath.pathest
#print axioms Regulation.Samples.FrequencyPath.moderate
#print axioms Regulation.Samples.FrequencyPath.transport
#print axioms Regulation.Samples.FrequencyPath.action
#print axioms Regulation.Samples.FrequencyPath.loopcomm
#print axioms Regulation.Samples.FrequencyPath.shifted_inverse
#print axioms weighted_log_sq
#print axioms taylor_step
#print axioms hsInner_bound_complex
#print axioms loop_trace_bound
#print axioms trace_bracket
#print axioms loop_formula
#print axioms deriv_series
#print axioms second_norm
#print axioms first_sign
#print axioms first_lower
#print axioms cell_adjoint
#print axioms second_weight
#print axioms second_upper
#print axioms commroot_step
#print axioms Regulation.Samples.FrequencyPath.trace_fast
#print axioms Regulation.Samples.FrequencyPath.cross_term
#print axioms Regulation.Samples.FrequencyPath.curvature
#print axioms Regulation.Samples.FrequencyPath.commroot
#print axioms Regulation.Samples.zero_step
#print axioms Regulation.Samples.FrequencyPath.row_extension
#print axioms Regulation.Samples.FrequencyPath.col_extension
#print axioms Regulation.Samples.rightFrom_step
#print axioms Regulation.Samples.tree_pair
#print axioms Regulation.Samples.tree_hex
#print axioms Regulation.Samples.cut_tree
#print axioms Regulation.Samples.frame_undo
#print axioms Regulation.Samples.TreeFrame.at_base
#print axioms Regulation.Samples.TreeFrame.closing_path
#print axioms Regulation.Samples.TreeFrame.U_unit
#print axioms Regulation.Samples.TreeFrame.R_unit
#print axioms Regulation.Samples.TreeFrame.cols
#print axioms Regulation.Samples.TreeFrame.cut_factor
#print axioms Regulation.Samples.TreeFrame.factor
#print axioms Regulation.Samples.TreeFrame.mixed_path
#print axioms Regulation.Samples.TreeFrame.own_flow
#print axioms Regulation.Samples.TreeFrame.at_vertex
#print axioms Regulation.Samples.TreeFrame.globalcomm
#print axioms Regulation.Samples.TreeFrame.H_frame
#print axioms Regulation.Samples.TreeFrame.H_sq
#print axioms Regulation.Samples.TreeFrame.globalcomp
#print axioms Regulation.Samples.TreeFrame.root_diag
#print axioms Regulation.Samples.TreeFrame.flow_diag
#print axioms Regulation.Samples.TreeFrame.H_hs
#print axioms Regulation.Samples.TreeFrame.logbins
#print axioms scaled_norm_gram
#print axioms relative_gram
#print axioms oscillation_cos
#print axioms integral_oscillation
#print axioms oscillation_small
#print axioms small_integral
#print axioms large_integral
#print axioms truncated_gap
#print axioms wave_mass
#print axioms flowEnergy_eq
#print axioms integrated_gap
#print axioms logEnergy_bound
#check Regulation.Samples.FrequencyPath.pathest
#check Regulation.Samples.FrequencyPath.action
#check Regulation.Samples.FrequencyPath.loopcomm
#check loop_formula
#check first_lower
#check second_upper
#check commroot_step
#check Regulation.Samples.FrequencyPath.commroot
#check Regulation.Samples.cut_tree
#check Regulation.Samples.TreeFrame.factor
#check Regulation.Samples.TreeFrame.globalcomm
#check Regulation.Samples.TreeFrame.globalcomp
#check Regulation.Samples.TreeFrame.logbins
#check integral_oscillation
#check truncated_gap
#print axioms traceNorm_product
#print axioms traceNorm_diff
#print axioms traceNorm_comm
#print axioms rootRatio_gap
#print axioms weighted_gap_right
#print axioms weighted_gap_left
#print axioms factor_gap
#print axioms gap_hs
#print axioms gap_trace
#print axioms comm_sq_frame
#print axioms logEnergy_right
#print axioms logEnergy_left
#print axioms Regulation.Samples.TreeFrame.tracecomm
#print axioms Regulation.Samples.TreeFrame.weighted_logbins
#print axioms choose_translation
#print axioms floorShift_eq
#print axioms floorShift_mean
#print axioms split_far
#print axioms split_close
#print axioms split_ordered
#print axioms split_probability
#print axioms grid_probability
#print axioms grid_range
#print axioms grid_error_eq
#print axioms grid_integrable
#print axioms grid_expectation
#print axioms cut_cs
#print axioms capped_cut
#print axioms capped_sq
#print axioms grid_log_bound
#print axioms grid_comm_bound
#print axioms grid_select
#print axioms fast_grid
#print axioms log_grid
#print axioms comm_grid
#print axioms rootValue_bounds
#print axioms rootGrid_order
#print axioms rootGrid_square
#print axioms Regulation.Samples.TreeFrame.H_bound
#print axioms Regulation.Samples.TreeFrame.H_self
#print axioms Regulation.Samples.TreeFrame.tests_bound
#print axioms Regulation.Samples.TreeFrame.tests_energy
#print axioms Regulation.Samples.TreeFrame.translation
#print axioms Pinching.cut_one
#print axioms Pinching.cut_mul_left
#print axioms Pinching.cut_idem
#print axioms Pinching.cut_smul
#print axioms Pinching.cut_mono
#print axioms Pinching.cut_nonneg
#print axioms Pinching.cut_square
#print axioms Pinching.cut_diag
#print axioms Pinching.cut_round
#print axioms Pinching.inverse_round
#print axioms Pinching.round_inverse
#print axioms Pinching.inverse_comm
#print axioms Pinching.scaled_self
#print axioms Pinching.scaled_norm
#print axioms Pinching.cut_trace
#print axioms Pinching.cut_orthogonal
#print axioms Pinching.cut_pythagoras
#print axioms Pinching.contraction
#print axioms Pinching.defect_identity
#print axioms Pinching.adjoint_defect
#print axioms Pinching.normal_defect
#print axioms Pinching.scaled_pair
#print axioms Pinching.scaled_comm
#print axioms weighted_cyclic
#print axioms weighted_identity
#print axioms weighted_two_sq
#print axioms weighted_pos
#print axioms trace_pair_op
#print axioms weighted_interpolation
#print axioms sqrt_commuting
#print axioms weighted_one_trace
#print axioms DecayScale.SquareLE.trans
#print axioms DecayScale.SquareLE.gram
#print axioms DecayScale.SquareLE.right
#print axioms DecayScale.SquareLE.left
#print axioms DecayScale.SquareLE.pin
#print axioms SeqPinch.scaled_self
#print axioms SeqPinch.pin_scaled
#print axioms SeqPinch.pin_idem
#print axioms SeqPinch.pin_rounded
#print axioms SeqPinch.fixed_mul
#print axioms SeqPinch.scaled_rounded
#print axioms SeqPinch.rounded_scaled
#print axioms SeqPinch.scaled_poly
#print axioms SeqPinch.right_fixed
#print axioms SeqPinch.left_fixed
#print axioms LogPartition.left
#print axioms LogPartition.right
#print axioms LogPartition.compressed_left
#print axioms LogPartition.compressed_right
#print axioms LogPartition.V_poly
#print axioms LogPartition.Z_poly
#print axioms LogPartition.Z_self
#print axioms LogPartition.ZV
#print axioms LogPartition.ZZ_one
#print axioms LogPartition.ZZ
#print axioms LogPartition.normal_one
#print axioms LogPartition.normal
#print axioms LogPartition.ZV_adj
#print axioms LogPartition.central
#print axioms LogPartition.set_poly
#print axioms LogPartition.family
#print axioms Regulation.Samples.TreeFrame.partition_fixed
#print axioms Regulation.Samples.TreeFrame.partition_bounds
#print axioms Regulation.Samples.TreeFrame.partition_square
#print axioms Regulation.Samples.TreeFrame.partition_mass
#print axioms Regulation.Samples.TreeFrame.partition_lo
#print axioms Regulation.Samples.TreeFrame.partition_hi
#print axioms Regulation.Samples.TreeFrame.compare_root
#print axioms Regulation.Samples.TreeFrame.compressed
#print axioms comm_trace_transfer
#print axioms trace_transfer
#print axioms first_to_second
#print axioms component_self
#print axioms assemble
#print axioms component_poly
#print axioms component_commute
#print axioms component_pair
#print axioms component_normal
#check Regulation.Samples.TreeFrame.tracecomm
#check Regulation.Samples.TreeFrame.weighted_logbins
#check Regulation.Samples.TreeFrame.translation
#check Regulation.Samples.TreeFrame.partition_bounds
#check Regulation.Samples.TreeFrame.compressed
#check grid_probability
#check grid_expectation
#check grid_log_bound
#check grid_comm_bound
#check Pinching.cut_square
#check Pinching.scaled_norm
#check weighted_interpolation
#check weighted_one_trace
#check Pinching.normal_defect
#check LogPartition.ZZ
#check LogPartition.ZV
#check LogPartition.normal
#check LogPartition.family
#print axioms midpoint_error
#print axioms midpoint_norm
#print axioms grid_fixed
#print axioms midpoint_fixed
#print axioms CentralFamily.pinch
#print axioms CentralFamily.refine_grid
#print axioms Midpoints.step
#print axioms CentralFamily.process
#print axioms CentralFamily.successive
#print axioms Midpoints.all_error
#print axioms Midpoints.op_bound
#print axioms Midpoints.weight_error
#print axioms Midpoints.joint
#print axioms DecayScale.large_lower
#print axioms DecayScale.large_pos
#print axioms DecayScale.large_sq
#print axioms DecayScale.spacing_pos
#print axioms DecayScale.spacing_le
#print axioms DecayScale.inv_spacing
#print axioms DecayScale.spacing_limit
#print axioms DecayScale.spacing_cancel
#print axioms DecayScale.spacing_product_limit
#print axioms DecayScale.common_degree
#print axioms DecayScale.Near.vanishing
#print axioms VanishingHS.symm
#print axioms VanishingHS.trans
#print axioms VanishingHS.add
#print axioms VanishingHS.smul
#print axioms VanishingHS.frame
#print axioms small_factor
#print axioms rounded_product_bound
#print axioms midpoint_limit
#print axioms product_limit
#print axioms Midpoints.vanishing
#print axioms Midpoints.products
#print axioms CentralFamily.common_basis
#print axioms assemble_diag
#print axioms assemble_pin
#print axioms assemble_single
#print axioms assemble_product
#print axioms LogPartition.scaled_edge
#print axioms LogPartition.scaled_close
#print axioms LogPartition.diagonalize
#print axioms Regulation.Samples.TreeFrame.diagonal_edges
#print axioms Regulation.Samples.diagonal_gauge
#print axioms IntegralProbe.diagonal_row
#print axioms IntegralProbe.diagonal_mixing
#print axioms IntegralProbe.direct_side
#print axioms IntegralProbe.direct_penalty
#print axioms IntegralProbe.direct_unscaled
#print axioms IntegralProbe.direct_iterated
#print axioms IntegralProbe.direct_pair
#print axioms IntegralProbe.direct_objective
#print axioms IntegralProbe.one_mass
#print axioms IntegralProbe.scalar_upper
#print axioms IntegralProbe.direct_upper
#print axioms IntegralProbe.scalar_le_best
#print axioms IntegralProbe.changeTail_limit
#print axioms IntegralProbe.change_estimate
#print axioms IntegralProbe.mass_convergence
#print axioms IntegralProbe.objective_convergence
#print axioms IntegralProbe.gauge_objective
#print axioms IntegralProbe.Repair.limits
#print axioms IntegralProbe.Repair.changed
#print axioms IntegralProbe.Repair.le_scalar
#print axioms IntegralProbe.best_eq_fixed
#check CentralFamily.successive
#check Midpoints.joint
#check CentralFamily.common_basis
#check LogPartition.diagonalize
#check Regulation.Samples.TreeFrame.diagonal_edges
#check Regulation.Samples.diagonal_gauge
#check IntegralProbe.direct_objective
#check IntegralProbe.direct_upper
#check IntegralProbe.change_estimate
#check IntegralProbe.objective_convergence
#check IntegralProbe.Repair.le_scalar
#check IntegralProbe.best_eq_fixed
#print axioms OrthogonalMap.columns_iso
#print axioms hsInner_cross
#print axioms flag_inner
#print axioms OrthogonalMap.flag_cross
#print axioms OrthogonalMap.flag_inner_combine
#print axioms marginal_distance
#print axioms extended_overlap
#print axioms OrthogonalMap.combine_norm
#print axioms OrthogonalMap.flag_distance
#print axioms flagError_limit
#print axioms conditional_change
#print axioms OrthogonalMap.flag_uniform
#print axioms IntegralProbe.totalError_limit
#print axioms IntegralProbe.unit_error
#print axioms IntegralProbe.full_error
#print axioms IntegralProbe.errors_upper
#print axioms IntegralProbe.error_le_delta
#print axioms IntegralProbe.delta_bounds
#print axioms IntegralProbe.fixed_le_max
#print axioms IntegralProbe.scalar_error
#print axioms IntegralProbe.remove_regulation
#print axioms IntegralProbe.rectangular
#check OrthogonalMap.flag_distance
#check OrthogonalMap.flag_uniform
#check IntegralProbe.full_error
#check IntegralProbe.totalError_limit
#check IntegralProbe.delta_bounds
#check IntegralProbe.scalar_error
#check IntegralProbe.remove_regulation
#check IntegralProbe.rectangular
#print axioms support_cone
#print axioms full_state_pos
#print axioms shift_by_full
#print axioms state_from_pd
#print axioms selfPart_herm
#print axioms selfPart_state
#print axioms traceRe_state
#print axioms hull_state
#print axioms roofCone_line
#print axioms roofCone_interior
#print axioms roof_support
#print axioms kl_support
#print axioms logCharge_herm
#print axioms logCharge_value
#print axioms logCharge_scalar
#print axioms logCharge_blocks
#print axioms supported_kl
#print axioms supported_retained
#print axioms Six.ratio_lower
#print axioms Six.ratio_upper
#print axioms Six.shifted_ratio
#print axioms Six.ratio_limit
#print axioms Six.primitiveA_limit
#print axioms Six.primitiveB_limit
#print axioms Six.derivativeA
#print axioms Six.derivativeB
#print axioms Six.integralA
#print axioms Six.integralB
#print axioms Six.xlogx
#print axioms Six.det_basis
#print axioms Six.det_shift
#print axioms Six.det_shift_pos
#print axioms Six.diag_trace
#print axioms Six.kernel_diag
#print axioms Six.logdet_integral
#print axioms Six.det_ratio
#print axioms Six.det_expand
#print axioms Six.OffDiagonal.norm_eq
#print axioms Six.OffDiagonal.paired
#print axioms Six.OffDiagonal.trace_eq
#print axioms Six.OffDiagonal.shift
#print axioms Six.OffDiagonal.cyclic_eq
#print axioms Six.OffDiagonal.det_gap
#print axioms Six.OffDiagonal.det_le
#print axioms Six.OffDiagonal.entry
#print axioms Six.OffDiagonal.quadratic
#print axioms Six.OffDiagonal.positive
#print axioms Six.shift_limit
#print axioms Six.OffDiagonal.gain
#print axioms Six.OffDiagonal.gain_psd
#print axioms Six.common_column
#print axioms Six.gram_off
#print axioms Six.optimal_shift
#print axioms Six.optimal_phases
#check roof_support
#check kl_support
#check logCharge_scalar
#check logCharge_blocks
#check supported_kl
#check supported_retained
#check Six.xlogx
#check Six.det_ratio
#check Six.OffDiagonal.det_gap
#check Six.OffDiagonal.positive
#check Six.OffDiagonal.gain
#check Six.gram_off
#check Six.optimal_shift
#check Six.optimal_phases

/- Section S2. The logarithmic mean, the column estimate and the two support cases. -/
#print axioms Six.Axes.omega_L
#print axioms Six.Axes.L_omega
#print axioms Six.Axes.log_integral
#print axioms Six.Axes.differential_integral
#print axioms Six.Axes.omega_integral
#print axioms Six.Axes.kappa_pos
#print axioms Six.Axes.skew_hessian
#print axioms Six.Axes.skew
#print axioms Six.mean_geometric
#print axioms Six.Axes.logmean
#print axioms Six.Axes.wedge_eq
#print axioms Six.Axes.wedge
#print axioms Six.Axes.wedge_cs
#print axioms Six.Axes.column_augmented
#print axioms Six.Axes.column
#print axioms Six.Axes.hessian_bound
#print axioms Six.Axes.curvature_nonpos
#print axioms Six.Moving.curv
#print axioms Six.interior_concave
#print axioms Six.closed_concave
#print axioms Six.support_gain
#print axioms Six.supporting_scalar
#print axioms Six.positive_approximation
#print axioms Six.closed_matrix
#print axioms Six.prescribed_moduli
#print axioms six_from_blocks
#print axioms local_support
#print axioms restrict_local
#print axioms UnitaryCross.cross
#print axioms corner_two_rows
#print axioms mixed_star
#print axioms full_local_cases
#print axioms upper_via_classification
#print axioms strong_star
#check Six.Axes.kappa_pos
#check Six.Axes.skew
#check Six.Axes.column_augmented
#check Six.Axes.curvature_nonpos
#check Six.closed_concave
#check Six.supporting_scalar
#check Six.prescribed_moduli
#check local_support
#check restrict_local
#check corner_two_rows
#check mixed_star
#check full_local_cases
#check upper_via_classification
#check strong_star

/- Section S3. Spectral separation and growth in a kernel direction. -/
#print axioms IntegralProbe.emerging_bounds
#print axioms IntegralProbe.schur_identity
#print axioms IntegralProbe.schur_coefficient
#print axioms SVDBasis.schur_coefficient
#print axioms IntegralProbe.rank_one_coefficient
#print axioms IntegralProbe.window_growth
#print axioms IntegralProbe.rank_one_link
#check IntegralProbe.window_growth
#check IntegralProbe.rank_one_link

/- Section S4. Uniform estimates, regularization and averaged variational identities. -/
#print axioms Imaginary.dilation_holder
#print axioms Imaginary.singular_lipschitz
#print axioms Imaginary.quotient_bound
#print axioms Imaginary.path_lipschitz
#print axioms Imaginary.gamma_scale
#print axioms Imaginary.defect_total
#print axioms Shear.resolvent_bound
#print axioms Shear.fourth_bound
#print axioms Shear.integrate_fourth
#print axioms GainMap.expansion_fourth
#print axioms GainMap.flux_fourth
#print axioms IntegralProbe.Maximizing.exact_level
#print axioms IntegralProbe.real_level
#print axioms IntegralProbe.gap_after_repair
#print axioms integral_kernelTail_half
#print axioms kernel_integral_half
#print axioms GainMap.profile_half
#print axioms GainMap.Fit.cutoff_profile
#print axioms IntegralProbe.sign_gram_bounds
#print axioms IntegralProbe.sign_loss
#print axioms IntegralProbe.smoothed_exact
#print axioms IntegralProbe.smoothed_change
#print axioms Comparison.smooth_error
#print axioms IntegralProbe.smoothed_functional
#print axioms IntegralProbe.smooth_dominated
#print axioms IntegralProbe.smooth_near
#print axioms IntegralProbe.smooth_truncations
#print axioms IntegralProbe.averaged_gradient_bound
#print axioms IntegralProbe.SmoothProblem.gradient_norm
#print axioms IntegralProbe.SmoothProblem.first_pair
#print axioms IntegralProbe.left_replacement
#print axioms IntegralProbe.residual_pair
#print axioms IntegralProbe.SmoothProblem.station_norm
#print axioms IntegralProbe.smooth_discrepancy_bound
#print axioms RelativeLog.log_coeff
#print axioms RelativeLog.row_log
#print axioms RelativeLog.col_log
#print axioms RelativeLog.log_difference
#print axioms IntegralProbe.Directions.coefficient_bound
#print axioms IntegralProbe.Directions.coefficient_integrable
#print axioms Shear.integrate_profile
#print axioms IntegralProbe.UniformExpansion.integrate_profile
#print axioms IntegralProbe.Directions.omega_first
#print axioms IntegralProbe.Directions.omega_second
#print axioms IntegralProbe.Directions.half_exponential
#print axioms IntegralProbe.Directions.omega_bound
#print axioms IntegralProbe.Directions.kernel_identity
#print axioms IntegralProbe.Directions.integrate_lower
#print axioms IntegralProbe.Directions.second_moment_lower
#print axioms IntegralProbe.SmoothProblem.omega_lower
#print axioms IntegralProbe.SmoothProblem.residual_small
#print axioms IntegralProbe.squared_probe
#print axioms IntegralProbe.residual_probes
#check Imaginary.dilation_holder
#check Shear.integrate_fourth
#check IntegralProbe.Maximizing.exact_level
#check IntegralProbe.smoothed_functional
#check IntegralProbe.SmoothProblem.gradient_norm
#check IntegralProbe.SmoothProblem.station_norm
#check IntegralProbe.Directions.second_moment_lower
#check IntegralProbe.SmoothProblem.residual_small
#check IntegralProbe.residual_probes

/- Section S6. Sizes of the two cut chains. -/
#print axioms Regulation.Samples.pair_card
#print axioms Regulation.Samples.hex_card
#check Regulation.Samples.pair_card
#check Regulation.Samples.hex_card

/- The one-dimensional partners and the first qutrit example. -/
#print axioms EC_unit_partner
#print axioms blockEF_unit_partner
#print axioms EC_unit
#print axioms EC_single
#print axioms blockChi_unit_partner
#print axioms capacity_unit_partner
#print axioms capacity_unit
#print axioms StrongChannel.capacity_eq
#print axioms Qutrit.triangular_schur
#check EC_unit_partner
#check capacity_unit_partner
#check Qutrit.triangular_schur

/- The rectangular version of S1(ii) and the rank-one endpoint of (kl). -/
#print axioms six_matrix_unit
#print axioms sixBlock_iff_matrix
#print axioms rank_one_kl_exact
#print axioms retained_kl_rank_two
#print axioms rank_one_retained_exact
#print MatrixSixBlock
#check rank_one_kl_exact
#check retained_kl_rank_two

/- The averaged signed spectral measure in Section S4. -/
#print axioms IntegralProbe.measurable_spectral
#print axioms IntegralProbe.MomentRule.exp_integrable
#print axioms IntegralProbe.MomentRule.integral
#print axioms IntegralProbe.MomentRule.variation_estimate
#print axioms IntegralProbe.MomentRule.difference_integral
#print axioms IntegralProbe.Directions.omega_integral
#print axioms IntegralProbe.Directions.omega_integrable
#print axioms IntegralProbe.Directions.expmoment
#print axioms IntegralProbe.Directions.measured_bound
#print axioms IntegralProbe.Directions.mass_zero
#print axioms IntegralProbe.Directions.first_integral
#print axioms IntegralProbe.Directions.second_integral
#print axioms IntegralProbe.Directions.shift_integral
#check IntegralProbe.Directions.omega_integral
#check IntegralProbe.Directions.omega_integrable
#check IntegralProbe.Directions.expmoment
#check IntegralProbe.Directions.mass_zero
#check IntegralProbe.Directions.first_integral
#check IntegralProbe.Directions.second_integral
#check IntegralProbe.Directions.shift_integral

#print axioms CoefficientFrame.select
#print axioms CoefficientFrame.slot_isometry
#print axioms CoefficientFrame.slot_disjoint
#print axioms CoefficientFrame.entry
#print axioms CoefficientFrame.overlap
#print axioms CoefficientFrame.pair
#print axioms CoefficientFrame.gram
#print axioms CoefficientFrame.lower
#print axioms CoefficientFrame.piece
#print axioms CoefficientFrame.half_eq
#print axioms CoefficientFrame.half_right
#print axioms CoefficientFrame.half_flag
#print axioms CoefficientFrame.factor
#print axioms CoefficientFrame.wide_mono
#print axioms CoefficientFrame.gram_floor
#print axioms CoefficientFrame.restriction
#print axioms CoefficientFrame.cut
#print axioms CoefficientFrame.cut_other
#print axioms CoefficientFrame.half_part
#print axioms CoefficientFrame.frame_lower
#print axioms CoefficientFrame.column_iso
#print axioms CoefficientFrame.flagged_lower
#print axioms CoefficientFrame.fill_mul
#print axioms CoefficientFrame.fill_other
#print axioms CoefficientFrame.middle_mul
#print axioms CoefficientFrame.sum_fill
#print axioms CoefficientFrame.middle_one
#print axioms CoefficientFrame.middle_inverse
#print axioms CoefficientFrame.decode
#print axioms CoefficientFrame.decoder_bound
#print axioms CoefficientFrame.decode_copies
#print axioms CoefficientFrame.decode_adjoint
#print axioms CoefficientFrame.compress_assemble
#print axioms CoefficientFrame.inverse_compressed
#print axioms CoefficientFrame.cancellation
#print axioms CoefficientFrame.compact_dimension
#print axioms CoefficientFrame.frame_dimension
#print axioms CoefficientFrame.uniform_weights
#print axioms CoefficientFrame.both_frames
#print axioms CoefficientFrame.inverse_bounds
#print axioms CoefficientFrame.flagged_factorization
#print axioms CoefficientFrame.invertible_on_ranges
#print axioms CoefficientFrame.flagged_cancellation
#print axioms Reset.InCross.split
#print axioms Reset.Split.support
#print axioms Reset.Split.pair
#print axioms Reset.Split.gram
#print axioms Reset.Split.remainder
#print axioms Reset.Split.contraction
#print axioms Reset.Split.single
#print axioms Reset.Split.output
#print axioms Reset.InCross.channel
#print axioms Reset.lift_split
#print axioms Reset.remainder_gram
#print axioms Reset.representation
#print axioms Reset.equal_channel
#print axioms Reset.characterization
#print axioms Reset.InCross.strong
#print axioms Reset.strong
#print axioms Reset.minimum
#print axioms IntegralProbe.amplitude_floor
#print axioms IntegralProbe.coefficient_floors
#print axioms IntegralProbe.label_inverse
#print axioms IntegralProbe.three_inverses
#print axioms IntegralProbe.sign_column
#print axioms IntegralProbe.sign_units
#print axioms IntegralProbe.left_divide
#print axioms IntegralProbe.right_divide
#print axioms IntegralProbe.diag_times
#print axioms IntegralProbe.probe_cancellation
#print axioms IntegralProbe.scaled_times
#print axioms IntegralProbe.signed_cancellation
#print axioms supportRanks_bounded
#print axioms upperRank_attained
#print axioms upperRank_state
#print axioms upperRank_le
#print axioms upperRank_mono
#print axioms eligible_iff_ranks
#print axioms outputRanks_bounded
#print axioms maxOutputRank_attained
#print axioms maxOutputRank_le
#print axioms maxOutputRank_image
#print axioms minimum_le_lift_formation
#print axioms lifted_joint_entropy
#print axioms lifted_schmidt_supports
#print axioms pure_lift_lower
#print axioms pure_support_criterion
#print axioms necessary_ranks
#print axioms global_pure_minimum
#print axioms minimum_by_supports
#check CoefficientFrame.frame_dimension
#check CoefficientFrame.gram
#check CoefficientFrame.flagged_factorization
#check CoefficientFrame.inverse_bounds
#check CoefficientFrame.invertible_on_ranges
#check CoefficientFrame.flagged_cancellation
#check CoefficientFrame.flagged_lower
#check IntegralProbe.coefficient_floors
#check IntegralProbe.three_inverses
#check IntegralProbe.sign_units
#check IntegralProbe.probe_cancellation
#check IntegralProbe.signed_cancellation
#check Reset.InCross.channel
#check Reset.representation
#check Reset.characterization
#check Reset.minimum
#check upperRank_state
#check eligible_iff_ranks
#check maxOutputRank_attained
#check maxOutputRank_image
#check minimum_le_lift_formation
#check lifted_joint_entropy
#check lifted_schmidt_supports
#check pure_support_criterion
#check necessary_ranks
#check minimum_by_supports

#print axioms Qutrit.mem_scaledSpace
#print axioms Qutrit.alternatingFrame_injective
#print axioms Qutrit.scaledSpace_dim
#print axioms Qutrit.scaledSpace_constant
#print axioms Qutrit.scaledSpace_upper
#print axioms Qutrit.scaledSpace_edge
#print axioms Qutrit.fullRange_of_columns
#print axioms Qutrit.scaledSpace_reduced
#print axioms upperRank_of_local_dimension
#print axioms upperRank_of_cross
#print axioms UnitaryCross.upperRank_le_two
#print axioms exact_support_frame
#print axioms full_of_reduced
#print axioms reduced_iff_full
#print axioms Qutrit.scaledSpace_state
#print axioms Qutrit.strict_extension
#print axioms Qutrit.rankPair.numeric
#print axioms Qutrit.second_scaledSpace
#print axioms Qutrit.example_ranks
#print axioms Qutrit.channel_maxima
#print axioms SchmidtExpansion.conjugate_adjoint
#print axioms SchmidtExpansion.expansion_iff
#print axioms schmidt_expansion
#print axioms SchmidtExpansion.factor
#print axioms SchmidtExpansion.card
#print axioms SchmidtExpansion.left
#print axioms SchmidtExpansion.right
#print axioms SchmidtExpansion.range_comp
#print axioms SchmidtExpansion.images
#print axioms minimum_on_separable
#print axioms Violation.entangled
#print axioms failure_iff_entangled
#print axioms upperRank_le_min
#print axioms previous_output_bound
#print axioms previous_strong
#print axioms previous_communication
#print axioms cost_product_of_eligible
#print axioms IntegralProbe.signBasis_square
#print axioms IntegralProbe.sign_diagonal
#print axioms IntegralProbe.sign_eigenvalues
#print axioms IntegralProbe.average_quotient
#print axioms IntegralProbe.average_derivative
#print axioms IntegralProbe.slopeBound_nonneg
#print axioms IntegralProbe.smooth_lip_pos
#print axioms IntegralProbe.smooth_lip
#print axioms IntegralProbe.objective_sandwich
#print axioms IntegralProbe.objective_modulus
#print axioms IntegralProbe.cost_derivative
#print axioms IntegralProbe.smooth_derivative
#print axioms IntegralProbe.uniform_objective
#check failure_iff_entangled
#check Qutrit.strict_extension
#check Qutrit.channel_maxima
#check previous_output_bound
#check previous_communication
#check cost_product_of_eligible
#check schmidt_expansion
#check SchmidtExpansion.images
#check IntegralProbe.sign_eigenvalues
#check IntegralProbe.smooth_derivative
#check IntegralProbe.objective_modulus
#check IntegralProbe.uniform_objective

#print axioms oscillation_integral_pos
#print axioms oscillation_quadratic_error
#print axioms oscillation_at_zero
#print axioms oscillation_at_infinity
#print axioms rootRatio_tanh
#print axioms weighted_log_gap
#check oscillation_at_zero
#check oscillation_at_infinity
#check rootRatio_tanh
#check weighted_log_gap

#print axioms EquivalentAlternating.unitary
#print axioms RankSpace.upper_one_dichotomy
#print axioms ranges_transpose_iff
#print axioms reduced_iff_kernel
#print axioms RankSpace.CommonLine.dimension
#print axioms Reduced.upper_two
#print axioms FullRange.three
#print axioms equivalent_alternating
#print axioms reduced_rank_cases
#print axioms skew_congruent
#print axioms skew_congruence
#print axioms square_factor_unit
#print axioms onto_three
#print axioms alternating_bases
#check reduced_iff_kernel
#check RankSpace.upper_one_dichotomy
#check Reduced.upper_two
#check reduced_rank_cases
#check skew_congruence
#check alternating_bases
#check EquivalentAlternating.unitary

#print axioms amp_ne_zero
#print axioms row_codimension
#print axioms cross_hyperplane
#check cross_hyperplane

#print axioms product_ensemble_separable
#print axioms copy_separable
#print axioms copied_marginals
#print axioms RankThree.separable_DF
#print axioms RankThree.first_minimum
#print axioms RankThree.second_minimum
#print axioms RankThree.product_minimum
#check copied_marginals
#check RankThree.separable_DF
#check RankThree.product_minimum

#print axioms combined_matrix_entropy
#print axioms rank_two_in_frame
#print axioms retained_matrices
#check rank_two_in_frame
#check retained_matrices

#print axioms IntegralProbe.quadratic_integral
#print axioms IntegralProbe.Directions.integrated_shifts
#print axioms IntegralProbe.Directions.signed_shift_lower
#print axioms IntegralProbe.Directions.signed_scale
#check IntegralProbe.Directions.integrated_shifts
#check IntegralProbe.Directions.signed_shift_lower
#check IntegralProbe.Directions.signed_scale

#print axioms IntegralProbe.choose_level
#print axioms IntegralProbe.CutData.exact
#print axioms IntegralProbe.Repair.paper_level
#print axioms IntegralProbe.maximizing_of_rapid
#print axioms IntegralProbe.Selection.floor_fast
#print axioms IntegralProbe.sign_spectral_floor
#print axioms tanh_control
#print axioms logEnergy_pair
#check IntegralProbe.Repair.paper_level
#check IntegralProbe.sign_spectral_floor
#check logEnergy_pair

#print axioms MarginalCost.convex
#print axioms MarginalCost.Scheme.rate
#print axioms MarginalCost.identical
#print axioms cost_product
#check cost_product

#print axioms Preparation.steers_kraus_iff
#print axioms Preparation.LOCC.formation_le
#print axioms Preparation.formation_continuity
#print axioms Preparation.Achievable.lower
#print axioms Preparation.prepare_mixed
#print axioms Preparation.Source.approximation
#print axioms Preparation.direct_at_limit
#print axioms Preparation.operational_eq
#print axioms Preparation.singlets_state
#print axioms Preparation.singlet_rate_iff
#print axioms Preparation.singlet_least
#print axioms Preparation.singlet_nats
#print axioms corollary_four_operational
#print axioms corollary_four_correlated_operational
#print axioms cost_product_operational
#check Preparation.singlet_least
#check Preparation.operational_limit
#check corollary_four_operational
#check corollary_four_correlated_operational

#print axioms Paper.theorem_one
#print axioms Paper.cor_two
#print axioms Paper.cor_two_witness
#print axioms Paper.cor_three
#print axioms Paper.cor_four
#print axioms Paper.cor_four_extension
#print axioms Paper.cor_five_local
#print axioms Paper.cor_five_all
#print axioms Paper.cor_five
#print axioms Paper.ensemble_bijection
#print axioms Paper.six_blocks_dependent
#print axioms Paper.exact_mix
#print axioms Paper.tail_from_mix
#print axioms Paper.objective_from_mix
#print axioms Paper.conditional_continuity
#print axioms Paper.probe_lower
#print axioms Paper.repair_all
#print axioms Paper.repair_trace_rate
#print axioms IntegralProbe.smooth_split_error
#print axioms IntegralProbe.smooth_seven_eighths
#print axioms CoefficientFrame.flag_gaps
#print axioms RelativeLog.both_sides
#print axioms IntegralProbe.component_estimates
#print axioms IntegralProbe.station_size
#print axioms Paper.real_scales
