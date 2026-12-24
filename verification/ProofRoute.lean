import StrongAdditivity
import Lean

/-!
# Proof dependencies for the paper

For each listed pair, follow references in the elaborated values of project
declarations. The two reductions share a single proof of scalar comparison.
The checks separate the main argument from supplementary consequences and
other estimates that are also proved in the library.

Reachability certifies the presence of references. Mathematical interpretation
of the statements and their hypotheses still requires reading the proofs.
-/

open Lean StrongAdditivity

namespace Verification

structure ProofRefs where
  seen : Std.HashSet Expr := {}
  theorems : NameSet := {}

-- Follow theorem references in terms. Omit binder types, whole universal types,
-- unused local values and the arguments of syntactically constant lambdas.
def proofRefs (names : NameSet) (e : Expr) (s : ProofRefs) : ProofRefs :=
  if s.seen.contains e then s else
  let t := { s with seen := s.seen.insert e }
  match e with
  | .const n _ => if names.contains n then { t with theorems := t.theorems.insert n } else t
  | .lam _ _ b _ => proofRefs names b t
  | .letE _ _ v b _ =>
    let after := proofRefs names b t
    if b.hasLooseBVar 0 then proofRefs names v after else after
  | .app f a =>
    let after := proofRefs names f t
    let used := match f with
      | .lam _ _ b _ => b.hasLooseBVar 0
      | _ => true
    if used then proofRefs names a after else after
  | .mdata _ b | .proj _ _ b => proofRefs names b t
  | _ => t

/-- Project-local constants occurring in proof and definition bodies.
The second pass follows theorem bodies alone, without crossing definitions.
Neither pass uses declaration signatures, imports or documentation as edges. -/
def bodyGraph (env : Environment) (proofsOnly := false) : NameMap (Array Name) := Id.run do
  let mut project : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`StrongAdditivity).isPrefixOf mod do continue
    for c in data.constants do
      if !proofsOnly || c.isTheorem then project := project.insert c.name
  let mut graph : NameMap (Array Name) := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`StrongAdditivity).isPrefixOf mod do continue
    for c in data.constants do
      unless project.contains c.name do continue
      let refs := match c.value? (allowOpaque := true) with
        | some e =>
          if proofsOnly then (proofRefs project e {}).theorems.toList.toArray
          else e.getUsedConstants.filter fun n => project.contains n
        | none => #[]
      graph := graph.insert c.name refs
  return graph

/-- Traverse the graph of references in elaborated bodies, starting at a theorem. -/
def reachable (g : NameMap (Array Name)) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut pending := [root]
  -- Each project declaration enters the stack at most once.
  for _ in [:g.size] do
    let n :: ns := pending | break
    pending := ns
    for m in g.getD n #[] do
      if !seen.contains m then
        seen := seen.insert m
        pending := m :: pending
  return seen

/-- One theorem and the results that must occur in its derivation. -/
structure Checkpoint where
  root : Name
  required : Array Name

def checkpoints : Array Checkpoint := #[
  -- Theorem 1 and the two reductions
  ⟨``strong_eligible, #[
    ``strongAt_of_eligible, ``two_block, ``upper_two_pure, ``IntegralProbe.uniform_objective,
    ``IntegralProbe.Maximizing.probe, ``IntegralProbe.Maximizing.fourier_transport,
    ``Regulation.Samples.FrequencyPath.loopcomm]⟩,
  ⟨``strongAt_of_eligible, #[
    ``strongAt_rank_two, ``strongAt_upper_two, ``strong_of_pure_on_support, ``EF_attained,
    ``EF_convex]⟩,
  ⟨``strongAt_rank_two, #[
    ``pure_rank_two_of_scalar, ``pure_rank_one_equality, ``rank_expansion, ``EF_le_retained,
    ``rank_two_retained]⟩,
  ⟨``rank_two_retained, #[
    ``supported_retained, ``supported_kl, ``outputRoof_le_kl, ``msw_roof]⟩,
  ⟨``supported_kl, #[
    ``kl_support, ``roof_support, ``support_cone, ``positive_outcome_of_full_rank,
    ``logCharge_scalar, ``logCharge_blocks]⟩,
  ⟨``upper_two_pure, #[
    ``two_row_compression, ``upper_of_two_rows, ``upper_via_classification, ``six_block]⟩,
  ⟨``upper_via_classification, #[
    ``restrict_local, ``full_local_cases, ``support_classification, ``small_of_compression,
    ``mixed_star, ``pure_scaled]⟩,
  ⟨``mixed_star, #[
    ``UnitaryCross.cross, ``corner_two_rows]⟩,
  ⟨``pure_scaled, #[
    ``six_from_blocks, ``Six.prescribed_moduli]⟩,
  ⟨``retained_two_kl, #[
    ``retained_kl_rank_two, ``rank_one_kl_exact, ``supported_kl]⟩,
  ⟨``support_classification, #[
    ``reduced_classification, ``reduced_of_full, ``reduced_iff_kernel, ``reduced_rank_cases,
    ``unitary_cross, ``EquivalentAlternating.unitary]⟩,
  ⟨``reduced_rank_cases, #[
    ``Reduced.upper_two, ``RankSpace.upper_one_dichotomy, ``RankSpace.CommonLine.dimension,
    ``classify_support, ``RankSpace.classify, ``RankSpace.Pivot.has_chart,
    ``RankSpace.Chart.classify, ``RankSpace.Chart.alternating_of_mixed,
    ``RankSpace.Chart.separated_cross, ``equivalent_alternating, ``RankSpace.proper_image_cross,
    ``FullRange.three]⟩,
  ⟨``unitary_cross, #[
    ``cross_hyperplane, ``normalize_cross, ``row_codimension, ``ket_axis]⟩,
  ⟨``EquivalentAlternating.unitary, #[
    ``alternating_bases, ``common_factor, ``thin_factor, ``skew_congruence, ``square_factor_unit,
    ``onto_three]⟩,
  ⟨``retained_matrices, #[
    ``rank_two_in_frame, ``expand_in, ``block_gram, ``blockCost_trace, ``combine_eq,
    ``measured_matrix_entropy, ``positive_outcome_of_full_rank, ``retained_kl_rank_two,
    ``EF_le_retained, ``combined_matrix_entropy]⟩,
  -- Section S2. Fixed moduli, optimal phases and the column inequality
  ⟨``Six.prescribed_moduli, #[
    ``Six.closed_matrix, ``Six.positive_approximation, ``Six.positive_blocks,
    ``Six.supporting_scalar]⟩,
  ⟨``Six.supporting_scalar, #[
    ``Six.support_gain, ``signed_phase_minimum]⟩,
  ⟨``Six.support_gain, #[
    ``Six.closed_concave, ``gain_homogeneous, ``support_cone]⟩,
  ⟨``signed_phase_minimum, #[
    ``Six.optimal_phases, ``Six.OffDiagonal.det_gap, ``Six.det_ratio, ``Six.xlogx]⟩,
  ⟨``Six.closed_concave, #[
    ``Six.closed_regularized, ``Six.interior_concave, ``Six.Moving.curv,
    ``Six.Axes.curvature_nonpos, ``Six.Axes.hessian_bound]⟩,
  ⟨``Six.Axes.hessian_bound, #[
    ``Six.Axes.column_cs, ``Six.Axes.column, ``Six.Axes.kappa_pos, ``Six.Axes.omega_L,
    ``Six.mean_geometric]⟩,
  ⟨``Six.Axes.column, #[
    ``Six.Axes.column_augmented, ``Six.Axes.wedge, ``Six.Axes.wedge_eq, ``Six.Axes.wedge_cs,
    ``Six.Axes.logmean]⟩,
  ⟨``Six.Axes.wedge, #[
    ``Six.Axes.skew, ``Six.Axes.skew_hessian, ``Six.OffDiagonal.gain, ``Six.OffDiagonal.det_gap]⟩,
  -- Lemma S1 and Section S3. Removing the regularizations and repairing maximizers
  ⟨``two_block, #[
    ``IntegralProbe.rectangular, ``pair_cycle, ``pair_data]⟩,
  ⟨``six_block, #[
    ``IntegralProbe.rectangular, ``hex_cycle, ``six_data]⟩,
  ⟨``IntegralProbe.rectangular, #[
    ``pad_square, ``IntegralProbe.remove_regulation, ``IntegralProbe.full_error,
    ``IntegralProbe.best_eq_fixed]⟩,
  ⟨``IntegralProbe.full_error, #[
    ``OrthogonalMap.flag_uniform, ``IntegralProbe.penalty_size, ``IntegralProbe.row_weights,
    ``IntegralProbe.col_weights]⟩,
  ⟨``IntegralProbe.best_eq_fixed, #[
    ``IntegralProbe.samples_from_maxima, ``IntegralProbe.Repair.le_scalar]⟩,
  ⟨``IntegralProbe.samples_from_maxima, #[
    ``IntegralProbe.invertible_max, ``IntegralProbe.Attains.remove_kernels,
    ``IntegralProbe.Attains.tails, ``IntegralProbe.repair_sample,
    ``IntegralProbe.repair_contraction]⟩,
  ⟨``IntegralProbe.Attains.kernels, #[
    ``IntegralProbe.Pressure.row_kernel, ``IntegralProbe.Pressure.col_kernel,
    ``IntegralProbe.rank_one_link, ``IntegralProbe.window_growth, ``IntegralProbe.schur_identity,
    ``IntegralProbe.emerging_bounds]⟩,
  ⟨``IntegralProbe.Attains.tails, #[
    ``IntegralProbe.Pressure.phase, ``IntegralProbe.gradient_bound,
    ``IntegralProbe.schur_integral]⟩,
  ⟨``six_block_matrix, #[
    ``sixBlock_iff_matrix, ``six_block, ``scalar_maximum]⟩,
  ⟨``two_block_matrix, #[
    ``twoBlock_iff_matrix, ``two_block, ``scalar_maximum]⟩,
  ⟨``OrthogonalMap.regular_flag, #[
    ``CoefficientFrame.flagged_lower, ``CoefficientFrame.half_flag, ``CoefficientFrame.lower,
    ``CoefficientFrame.gram, ``CoefficientFrame.frame_lower, ``CoefficientFrame.gram_floor,
    ``svd_exists]⟩,
  ⟨``CoefficientFrame.invertible_on_ranges, #[
    ``CoefficientFrame.flagged_factorization, ``CoefficientFrame.factor,
    ``CoefficientFrame.middle_inverse, ``CoefficientFrame.compress_assemble]⟩,
  ⟨``CoefficientFrame.flagged_cancellation, #[
    ``CoefficientFrame.cancellation, ``CoefficientFrame.middle_mul,
    ``CoefficientFrame.flagged_factorization]⟩,
  -- Section S4. First variation, two copies, and the integrated square
  ⟨``IntegralProbe.Maximizing.probe, #[
    ``IntegralProbe.residual_probes, ``IntegralProbe.make_problem,
    ``IntegralProbe.SmoothProblem.residual_small]⟩,
  ⟨``IntegralProbe.make_problem, #[
    ``IntegralProbe.Maximizing.exact_level, ``IntegralProbe.smooth_truncations,
    ``IntegralProbe.smoothed_functional, ``IntegralProbe.sign_spectral_floor,
    ``IntegralProbe.sign_eigenvalues, ``IntegralProbe.choose_level, ``IntegralProbe.sign_loss]⟩,
  ⟨``IntegralProbe.SmoothProblem.residual_small, #[
    ``IntegralProbe.SmoothProblem.station_norm, ``IntegralProbe.SmoothProblem.first_pair,
    ``IntegralProbe.Directions.second_moment_lower, ``IntegralProbe.Directions.first_integral,
    ``IntegralProbe.Directions.second_integral]⟩,
  ⟨``IntegralProbe.SmoothProblem.station_norm, #[
    ``IntegralProbe.SmoothProblem.gradient_norm, ``IntegralProbe.averaged_gradient_bound,
    ``Imaginary.dilation_holder, ``RelativeLog.uniform_row, ``RelativeLog.uniform_col,
    ``RelativeLog.range_log, ``RelativeLog.row_log]⟩,
  ⟨``IntegralProbe.Directions.second_moment_lower, #[
    ``IntegralProbe.Directions.signed_shift_lower, ``IntegralProbe.Directions.signed_scale,
    ``IntegralProbe.Directions.expmoment, ``kernel_integral_half]⟩,
  ⟨``IntegralProbe.Directions.integrate_lower, #[
    ``IntegralProbe.Directions.coefficient_bound,
    ``IntegralProbe.UniformExpansion.integrate_profile, ``GainMap.flux_fourth,
    ``Shear.integrate_fourth]⟩,
  ⟨``IntegralProbe.Directions.measured_bound, #[
    ``IntegralProbe.Directions.omega_integral, ``IntegralProbe.signed_estimate,
    ``IntegralProbe.MomentRule.variation_estimate,
    ``IntegralProbe.MomentRule.difference_integral, ``IntegralProbe.MomentRule.exp_integrable,
    ``IntegralProbe.measurable_spectral, ``IntegralProbe.Directions.joint_half,
    ``IntegralProbe.Directions.block_half]⟩,
  ⟨``IntegralProbe.Directions.shift_integral, #[
    ``IntegralProbe.Directions.kernel_lower, ``IntegralProbe.Directions.omega_integral]⟩,
  ⟨``IntegralProbe.Directions.second_integral, #[
    ``IntegralProbe.Directions.omega_second, ``IntegralProbe.Directions.omega_integral]⟩,
  ⟨``IntegralProbe.Directions.expmoment, #[
    ``IntegralProbe.MomentRule.variation_le, ``IntegralProbe.MomentRule.half_integral,
    ``IntegralProbe.Directions.half_sum, ``IntegralProbe.Directions.joint_half,
    ``IntegralProbe.Directions.block_half, ``GainMap.Fit.cutoff_profile,
    ``SVDBasis.half_relative, ``SVDBasis.half_error, ``SVDBasis.half_interpolation]⟩,
  ⟨``IntegralProbe.coefficient_floors, #[
    ``CoefficientFrame.uniform_weights, ``IntegralProbe.amplitude_floor]⟩,
  ⟨``IntegralProbe.signed_cancellation, #[
    ``IntegralProbe.sign_units, ``IntegralProbe.three_inverses, ``IntegralProbe.sign_column,
    ``IntegralProbe.sign_form, ``IntegralProbe.right_divide]⟩,
  ⟨``IntegralProbe.probe_cancellation, #[
    ``IntegralProbe.row_unit, ``IntegralProbe.col_unit, ``IntegralProbe.diag_times,
    ``IntegralProbe.right_divide]⟩,
  ⟨``IntegralProbe.sign_eigenvalues, #[
    ``IntegralProbe.sign_factor, ``IntegralProbe.sign_diagonal, ``IntegralProbe.signBasis_square]⟩,
  ⟨``IntegralProbe.smooth_derivative, #[
    ``IntegralProbe.smoothed_functional, ``IntegralProbe.average_derivative,
    ``IntegralProbe.average_taylor, ``IntegralProbe.cost_derivative, ``Imaginary.dilation_holder]⟩,
  ⟨``IntegralProbe.uniform_objective, #[
    ``IntegralProbe.objective_modulus, ``IntegralProbe.smooth_lip, ``IntegralProbe.mass_ceiling,
    ``IntegralProbe.smooth_change, ``IntegralProbe.sign_total, ``IntegralProbe.objective_scale]⟩,
  ⟨``IntegralProbe.Repair.uniform_probe, #[
    ``IntegralProbe.Maximizing.uniform_probe, ``IntegralProbe.residual_probes,
    ``IntegralProbe.make_problem, ``IntegralProbe.Directions.expmoment]⟩,
  ⟨``IntegralProbe.Directions.signed_shift_lower, #[
    ``IntegralProbe.Directions.integrated_shifts, ``IntegralProbe.Directions.shift_integral,
    ``IntegralProbe.Directions.kernel_identity,
    ``IntegralProbe.UniformExpansion.integrate_profile,
    ``IntegralProbe.Directions.coefficient_bound, ``Shear.integrate_fourth]⟩,
  ⟨``IntegralProbe.Directions.signed_scale, #[
    ``IntegralProbe.signed_estimate, ``IntegralProbe.quadratic_integral,
    ``IntegralProbe.Directions.mass_zero, ``IntegralProbe.Directions.omega_integrable,
    ``IntegralProbe.Directions.expmoment, ``kernel_integral_half]⟩,
  ⟨``IntegralProbe.Repair.paper_level, #[
    ``IntegralProbe.choose_level, ``IntegralProbe.CutData.exact, ``IntegralProbe.real_level,
    ``IntegralProbe.joint_floor, ``IntegralProbe.maxError_bounds]⟩,
  -- Section S5. Derivative commutators and Fourier transport
  ⟨``IntegralProbe.Maximizing.fourier_transport, #[
    ``IntegralProbe.smallcomm, ``IntegralProbe.uniform_transform, ``IntegralProbe.remove_windows,
    ``IntegralProbe.Harmonic.multipliers_lower, ``IntegralProbe.Harmonic.transform_beta,
    ``IntegralProbe.transfer_bound, ``IntegralProbe.sample_compare,
    ``IntegralProbe.sample_compare_rev, ``IntegralProbe.weight_bound]⟩,
  ⟨``IntegralProbe.smallcomm, #[
    ``IntegralProbe.Maximizing.probe, ``IntegralProbe.derivative_formula,
    ``IntegralProbe.derivative_error, ``IntegralProbe.row_derivative,
    ``IntegralProbe.col_derivative]⟩,
  ⟨``IntegralProbe.Maximizing.fourier_uniform, #[
    ``IntegralProbe.Maximizing.fourier_transport]⟩,
  ⟨``IntegralProbe.Repair.uniform_transport, #[
    ``IntegralProbe.Maximizing.fourier_uniform, ``IntegralProbe.Maximizing.fourier_transport,
    ``IntegralProbe.residual_probes]⟩,
  ⟨``IntegralProbe.Harmonic.multipliers_lower, #[
    ``IntegralProbe.Harmonic.psi_transform, ``IntegralProbe.Harmonic.second_transform,
    ``IntegralProbe.Harmonic.transform_bell, ``IntegralProbe.Harmonic.transform_logistic]⟩,
  ⟨``IntegralProbe.transfer_bound, #[
    ``IntegralProbe.relative_bound]⟩,
  ⟨``IntegralProbe.uniform_transform, #[
    ``IntegralProbe.Harmonic.multipliers_lower]⟩,
  ⟨``IntegralProbe.weight_bound, #[
    ``IntegralProbe.Harmonic.uniform_wave]⟩,
  ⟨``IntegralProbe.uniform_estimates, #[
    ``IntegralProbe.finite_estimates, ``IntegralProbe.Selection.estimates,
    ``IntegralProbe.Selection.repaired, ``IntegralProbe.Selection.probes,
    ``IntegralProbe.Selection.floor_fast, ``IntegralProbe.Maximizing.probe,
    ``IntegralProbe.Maximizing.fourier_transport]⟩,
  -- Section S6. Single-cycle loops, logarithmic bins and diagonalization
  ⟨``IntegralProbe.Repair.le_scalar, #[
    ``IntegralProbe.Repair.maximizing, ``Regulation.Samples.diagonal_gauge,
    ``IntegralProbe.mass_convergence, ``IntegralProbe.objective_convergence,
    ``IntegralProbe.direct_upper, ``IntegralProbe.uniform_objective,
    ``IntegralProbe.Repair.changed, ``IntegralProbe.gauge_objective]⟩,
  ⟨``Regulation.Samples.diagonal_gauge, #[
    ``Regulation.Samples.cut_tree, ``Regulation.Samples.TreeFrame.diagonal_edges,
    ``LogPartition.diagonalize]⟩,
  ⟨``Regulation.Samples.TreeFrame.diagonal_edges, #[
    ``Regulation.Samples.TreeFrame.compressed, ``Regulation.Samples.TreeFrame.globalcomm,
    ``Regulation.Samples.TreeFrame.globalcomp, ``Regulation.Samples.TreeFrame.logbins]⟩,
  ⟨``Regulation.Samples.TreeFrame.globalcomm, #[
    ``Regulation.Samples.FrequencyPath.commroot, ``Regulation.Samples.FrequencyPath.loopcomm,
    ``Regulation.Samples.FrequencyPath.trace_fast]⟩,
  ⟨``Regulation.Samples.FrequencyPath.loopcomm, #[
    ``Regulation.Samples.FrequencyPath.transport, ``Regulation.Samples.step_action,
    ``IntegralProbe.Maximizing.fourier_transport]⟩,
  ⟨``LogPartition.diagonalize, #[
    ``CentralFamily.common_basis, ``weighted_interpolation, ``LogPartition.ZV, ``LogPartition.ZZ,
    ``LogPartition.normal]⟩,
  ⟨``IntegralProbe.objective_convergence, #[
    ``IntegralProbe.uniform_objective, ``IntegralProbe.smooth_lip, ``IntegralProbe.smooth_change,
    ``IntegralProbe.sign_loss, ``IntegralProbe.mass_convergence]⟩,
  ⟨``IntegralProbe.Repair.changed, #[
    ``IntegralProbe.gauge_objective, ``IntegralProbe.Repair.limits,
    ``IntegralProbe.objective_convergence]⟩,
  ⟨``IntegralProbe.direct_upper, #[
    ``IntegralProbe.direct_objective, ``IntegralProbe.objective_scale,
    ``IntegralProbe.direct_penalty, ``IntegralProbe.direct_pair]⟩,
  ⟨``Regulation.Samples.TreeFrame.logbins, #[
    ``Regulation.Samples.TreeFrame.globalcomm, ``integrated_gap, ``truncated_gap,
    ``integral_oscillation]⟩,
  ⟨``Regulation.Samples.TreeFrame.tracecomm, #[
    ``Regulation.Samples.TreeFrame.logbins, ``gap_trace, ``gap_hs, ``factor_gap, ``rootRatio_gap,
    ``rootRatio_tanh, ``tanh_control]⟩,
  ⟨``Regulation.Samples.TreeFrame.translation, #[
    ``grid_probability, ``grid_expectation, ``choose_translation,
    ``Regulation.Samples.TreeFrame.weighted_logbins]⟩,
  ⟨``CentralFamily.common_basis, #[
    ``CentralFamily.successive, ``CentralFamily.refine_grid, ``grid_select, ``midpoint_error]⟩,
  ⟨``LogPartition.ZZ, #[
    ``LogPartition.ZZ_one, ``weighted_interpolation]⟩,
  ⟨``LogPartition.normal, #[
    ``LogPartition.normal_one, ``weighted_interpolation]⟩,
  ⟨``Regulation.Samples.TreeFrame.weighted_logbins, #[
    ``logEnergy_pair, ``weighted_log_gap, ``weighted_gap_left, ``weighted_gap_right,
    ``Regulation.Samples.TreeFrame.globalcomm]⟩,
  -- Corollaries and examples
  ⟨``corollary_two, #[
    ``minimum_by_supports, ``Smin_product_le, ``le_Smin_of_pure, ``global_pure_minimum,
    ``maxOutputRank_image, ``pure_support_criterion, ``strong_eligible]⟩,
  ⟨``pure_witness, #[
    ``necessary_ranks, ``pure_support_criterion, ``rank_left, ``rank_right]⟩,
  ⟨``corollary_three, #[
    ``strong_at, ``strong_eligible, ``EF_subadditive]⟩,
  ⟨``corollary_four, #[
    ``strong_at, ``strong_eligible, ``EC_add, ``EC_single, ``EC_unit_partner, ``blockEF_add,
    ``EC_limit]⟩,
  ⟨``corollary_four_correlated, #[
    ``strong_eligible, ``EC_correlated, ``peel_many, ``blockEF_correlated, ``EC_limit]⟩,
  ⟨``corollary_five_local, #[
    ``fixed_with_mutual, ``strong_eligible, ``fixedChi_strong, ``msw_parallel, ``msw_roof,
    ``mutual_nonneg]⟩,
  ⟨``corollary_five, #[
    ``eligible_channel, ``strong_eligible, ``StrongChannel.communication,
    ``StrongChannel.chi_add, ``StrongChannel.capacity_add, ``StrongChannel.blockChi_add,
    ``capacity_unit_partner, ``capacity_limit]⟩,
  ⟨``RankThree.counterexample, #[
    ``RankThree.bell_measurement, ``RankThree.projection_identity, ``RankThree.formation_DF,
    ``RankThree.minimum_excess]⟩,
  ⟨``Qutrit.first_npt, #[
    ``Qutrit.triangular_schur, ``Qutrit.schur_diagonals]⟩,
  ⟨``Qutrit.second_npt, #[
    ``Qutrit.second_minor, ``Qutrit.second_complement_minor, ``Qutrit.pair_eigenvector]⟩,
  ⟨``Reset.characterization, #[
    ``Reset.InCross.channel, ``Reset.InCross.split, ``Reset.Split.output, ``Reset.Split.pair,
    ``Reset.representation, ``Reset.remainder_gram]⟩,
  ⟨``Reset.minimum, #[
    ``Reset.characterization, ``Reset.InCross.strong, ``mixed_cross, ``StrongChannel.minimum]⟩,
  ⟨``pure_support_criterion, #[
    ``lifted_schmidt_supports, ``pure_lift_lower, ``lifted_joint_entropy,
    ``minimum_le_lift_formation, ``pullback_ket, ``le_roof_of_support, ``strong_flip_iff,
    ``strong_eligible]⟩,
  ⟨``counterexample_dimensions, #[
    ``failure_iff, ``pure_witness, ``dimensions_of_high_rank]⟩,
  ⟨``qubit_minimum, #[
    ``corollary_two, ``strong_eligible]⟩,
  ⟨``Qutrit.minimum_equalities, #[
    ``corollary_two, ``Qutrit.second_upper]⟩,
  ⟨``Qutrit.communication_equalities, #[
    ``corollary_five, ``Qutrit.second_upper]⟩,
  ⟨``failure_iff_entangled, #[
    ``failure_iff, ``Violation.entangled, ``minimum_on_separable, ``entropy_prod,
    ``mean_output_le]⟩,
  ⟨``lifted_schmidt_supports, #[
    ``schmidt_expansion, ``svd_exists, ``SchmidtExpansion.expansion_iff,
    ``SchmidtExpansion.images, ``SchmidtExpansion.left, ``SchmidtExpansion.right,
    ``SchmidtExpansion.lift, ``SchmidtExpansion.card, ``CoefficientFrame.compact_dimension]⟩,
  ⟨``Qutrit.strict_extension, #[
    ``Qutrit.scaledSpace_dim, ``Qutrit.scaledSpace_upper, ``Qutrit.scaledSpace_constant,
    ``Qutrit.scaledSpace_reduced, ``Qutrit.scaledSpace_edge, ``Qutrit.excludes_cross,
    ``Qutrit.cross_rank_one, ``full_of_reduced, ``strong_eligible]⟩,
  ⟨``Qutrit.scaledSpace_state, #[
    ``subspace_frame, ``frame_support, ``Qutrit.scaledSpace_dim]⟩,
  ⟨``Qutrit.channel_maxima, #[
    ``maxOutputRank_image, ``Qutrit.first_pair, ``Qutrit.second_pair, ``Qutrit.rankPair.numeric]⟩,
  ⟨``previous_strong, #[
    ``upperRank_of_local_dimension, ``upperRank_of_cross, ``UnitaryCross.cross,
    ``strong_eligible]⟩,
  ⟨``previous_communication, #[
    ``previous_output_bound, ``corollary_five, ``upperRank_of_cross,
    ``upperRank_of_local_dimension]⟩,
  ⟨``cost_product_of_eligible, #[
    ``corollary_four, ``corollary_four_correlated]⟩,
  ⟨``qubit_reference_minimum, #[
    ``qubit_reference_roof, ``qubit_input_reference, ``retained_two, ``rank_one_input_exact,
    ``Smin_le_roof]⟩,
  ⟨``corollary_five_fixed, #[
    ``eligible_channel, ``StrongChannel.fixed_le, ``strong_eligible]⟩,
  ⟨``eligible_block_chi, #[
    ``eligible_channel, ``StrongChannel.blockChi_add]⟩,
  ⟨``RankThree.product_minimum, #[
    ``corollary_two, ``RankThree.first_minimum, ``RankThree.second_minimum,
    ``RankThree.minimum_BE, ``RankThree.formation_DF]⟩,
  ⟨``copied_marginals, #[
    ``copy_separable, ``copied_example, ``product_ensemble_separable]⟩,
  ⟨``RankThree.separable_DF, #[
    ``RankThree.product_decomposition, ``product_ensemble_separable]⟩,
  ⟨``log_two_gain, #[
    ``copied_example, ``copy_kl, ``copy_penalized, ``uniform_divergence]⟩,
  -- The product of marginals in the unrestricted case
  ⟨``cost_product, #[
    ``MarginalCost.crossed_cost, ``MarginalCost.crossed_left, ``MarginalCost.crossed_right,
    ``MarginalCost.identical, ``MarginalCost.twice]⟩,
  ⟨``MarginalCost.identical, #[
    ``MarginalCost.convex, ``MarginalCost.scheme_exists, ``MarginalCost.Scheme.rate,
    ``MarginalCost.recover, ``MarginalCost.radius_limit]⟩,
  ⟨``MarginalCost.convex, #[
    ``MarginalCost.binary_prefix, ``MarginalCost.affine, ``EC_limit, ``EF_convex]⟩,
  ⟨``MarginalCost.scheme_exists, #[
    ``MarginalCost.direction, ``MarginalCost.column_bound, ``MarginalCost.perturb_cp,
    ``MarginalCost.Direction.output_left, ``MarginalCost.Direction.output_right,
    ``MarginalCost.noise_increase]⟩,
  ⟨``MarginalCost.Scheme.rate, #[
    ``MarginalCost.Scheme.power, ``MarginalCost.Increase.product,
    ``MarginalCost.Scheme.formation, ``MarginalCost.grid, ``entropy_concave, ``EF_attained,
    ``EC_limit]⟩,
  -- Operational entanglement cost
  ⟨``Preparation.steers_kraus_iff, #[
    ``Preparation.bundle_gram, ``Preparation.steers_iff, ``Preparation.post_remote]⟩,
  ⟨``Preparation.LOCC.formation_le, #[
    ``Preparation.steers_iff, ``Preparation.post_remote, ``entropy_complement, ``entropy_concave,
    ``EF_convex]⟩,
  ⟨``Preparation.formation_continuity, #[
    ``Preparation.tagged_cost, ``Preparation.tagged_marginal, ``Preparation.retained_continuity,
    ``Preparation.copied_label, ``Preparation.retained_conditional, ``EF_attained,
    ``EF_le_retained]⟩,
  ⟨``Preparation.Achievable.lower, #[
    ``Preparation.converse_bound, ``Preparation.LOCC.formation_le, ``Preparation.small_penalty,
    ``Preparation.per_copy, ``Preparation.input_bound, ``Preparation.formation_continuity,
    ``Preparation.penalty_power]⟩,
  ⟨``Preparation.prepare_mixed, #[
    ``Preparation.prepare_pure, ``Preparation.LOCC.randomize, ``Preparation.spread,
    ``Preparation.change_frame, ``Preparation.shift_average, ``Preparation.steers_iff,
    ``Preparation.LOCC.onRight]⟩,
  ⟨``Preparation.Source.approximation, #[
    ``Preparation.truncate, ``Preparation.normalize_cut, ``Preparation.cropped_mass,
    ``Preparation.cropped_inner, ``Preparation.keep_dimension, ``Preparation.discard_chebyshev,
    ``Preparation.mixture_sq]⟩,
  ⟨``Preparation.direct_at_limit, #[
    ``Preparation.direct, ``Preparation.rounded_rates, ``Preparation.linear_gap,
    ``Preparation.source_bounds, ``Preparation.Source.variance_join,
    ``Preparation.Source.mean_join, ``Preparation.Source.transfer, ``power_join,
    ``Preparation.Source.prepares, ``Preparation.Source.approximation,
    ``Preparation.prepare_mixed, ``EC_limit]⟩,
  ⟨``Preparation.operational_eq, #[
    ``Preparation.least_rate, ``Preparation.Achievable.lower, ``Preparation.direct_at_limit]⟩,
  ⟨``Preparation.singlet_rate_iff, #[
    ``Preparation.singlet_iff, ``Preparation.singlets_right, ``Preparation.trace_le_bures,
    ``Preparation.bures_sq, ``Preparation.rate_units]⟩,
  ⟨``Preparation.singlet_nats, #[
    ``Preparation.singlet_eq, ``Preparation.operational_eq, ``Preparation.singlet_least,
    ``Preparation.singlet_rate_iff]⟩,
  ⟨``corollary_four_operational, #[
    ``corollary_four, ``strong_eligible, ``Preparation.operational_eq]⟩,
  ⟨``corollary_four_correlated_operational, #[
    ``corollary_four_correlated, ``strong_eligible, ``peel_many, ``Preparation.operational_eq]⟩,
  ⟨``cost_product_operational, #[
    ``cost_product, ``MarginalCost.identical, ``Preparation.operational_eq]⟩
]

/-- Other estimates in the library that are separate from the proof of Theorem 1. -/
def separateResults : Array Name := #[
  ``scalar_test, ``diagonal_ensemble, ``six_of_scalar, ``compare_curves,
  ``Regulation.Samples.Hypotheses.diagonal_limit, ``twoBlock_of_cycle, ``sixBlock_of_cycle,
  ``trial_cubic, ``IntegralProbe.tests_exist, ``IntegralProbe.smooth_tests, ``kl_bound,
  ``flag_lower, ``Reset.characterization, ``IntegralProbe.change_estimate
]

/-- The continuous proof of Lemma S1, from both branches of Theorem 1 back
to the two-copy variation, and its applications in the main text. Each path
here must consist entirely of theorems. -/
def theoremPaths : Array Checkpoint := #[
  ⟨``strong_eligible, #[
    ``Paper.conditional_continuity, ``RelativeLog.support_log, ``RelativeLog.sandwich]⟩,
  ⟨``Paper.theorem_one, #[
    ``strong_eligible, ``Paper.ranks_iff, ``Paper.formation_min]⟩,
  ⟨``Paper.cor_two, #[
    ``corollary_two, ``Paper.min_eq]⟩,
  ⟨``Paper.cor_two_witness, #[
    ``necessary_ranks]⟩,
  ⟨``Paper.cor_three, #[
    ``corollary_three, ``Paper.form_eq]⟩,
  ⟨``Paper.cor_four, #[
    ``corollary_four_operational]⟩,
  ⟨``Paper.cor_four_extension, #[
    ``corollary_four_correlated_operational]⟩,
  ⟨``Paper.cor_five_local, #[
    ``corollary_five_local, ``Paper.fixed_max]⟩,
  ⟨``Paper.cor_five, #[
    ``corollary_five, ``Paper.one_use]⟩,
  ⟨``Paper.cor_five_all, #[
    ``eligible_channel, ``Paper.fixed_eq]⟩,
  ⟨``Paper.ensemble_bijection, #[
    ``pullback_ensemble, ``Paper.positive_mix, ``Paper.positive_mean, ``Paper.lift_ket_injective]⟩,
  ⟨``Paper.six_blocks_dependent, #[
    ``six_blocks, ``Paper.part_eq, ``Paper.paddedEntropy, ``Paper.paddedNorm]⟩,
  ⟨``Paper.objective_from_mix, #[
    ``Paper.entropy_mixture, ``Paper.exact_mix, ``Paper.combined_gap, ``Paper.operator_cost]⟩,
  ⟨``OrthogonalMap.flag_uniform, #[
    ``Paper.conditional_continuity, ``Paper.common_state, ``Paper.binary_gap,
    ``Paper.binary_conditional]⟩,
  ⟨``IntegralProbe.mix_bound, #[
    ``Paper.logarithmic_mix, ``Paper.exact_mix]⟩,
  ⟨``Paper.repair_all, #[
    ``repair_distance]⟩,
  ⟨``Paper.repair_trace_rate, #[``Paper.repair_all, ``IntegralProbe.repair_contraction]⟩,
  ⟨``IntegralProbe.smooth_seven_eighths, #[
    ``IntegralProbe.smooth_split_error, ``IntegralProbe.penalty_tail_log,
    ``IntegralProbe.sign_total_binary, ``Paper.tail_from_mix, ``Paper.exact_mix,
    ``IntegralProbe.sign_entropy]⟩,
  ⟨``IntegralProbe.component_estimates, #[
    ``CoefficientFrame.flag_floor, ``CoefficientFrame.flag_gaps, ``CoefficientFrame.both_frames,
    ``CoefficientFrame.decoder_bound, ``IntegralProbe.sign_gaps, ``IntegralProbe.probe_gaps,
    ``IntegralProbe.amplitude_floor, ``IntegralProbe.all_cutoffs, ``RelativeLog.both_sides]⟩,
  ⟨``RelativeLog.both_sides, #[
    ``RelativeLog.range_log, ``RelativeLog.factor_bound, ``RelativeLog.lower_eq,
    ``RelativeLog.left_adj]⟩,
  ⟨``RelativeLog.range_log, #[
    ``RelativeLog.sandwich, ``RelativeLog.edge_log_exact, ``RelativeLog.support_log,
    ``RelativeLog.supported_norm, ``RelativeLog.op_compare]⟩,
  ⟨``RelativeLog.sandwich, #[
    ``RelativeLog.reference_bounds, ``RelativeLog.output_lower, ``RelativeLog.output_upper]⟩,
  ⟨``IntegralProbe.station_size, #[
    ``IntegralProbe.laplace_first, ``IntegralProbe.probe_first, ``IntegralProbe.probe_complexity,
    ``IntegralProbe.density_mass]⟩,
  ⟨``Paper.real_scales, #[
    ``IntegralProbe.uniform_estimates]⟩,
  ⟨``strong_eligible, #[``two_block, ``six_block, ``supported_kl, ``support_classification]⟩,
  ⟨``strong_rank_two, #[``two_block, ``supported_kl]⟩,
  ⟨``strong_upper_two, #[``six_block, ``support_classification, ``Six.prescribed_moduli]⟩,
  ⟨``two_block, #[``IntegralProbe.rectangular]⟩,
  ⟨``six_block, #[``IntegralProbe.rectangular]⟩,
  ⟨``IntegralProbe.rectangular, #[``IntegralProbe.best_eq_fixed]⟩,
  ⟨``IntegralProbe.best_eq_fixed, #[
    ``IntegralProbe.samples_from_maxima, ``IntegralProbe.Repair.le_scalar]⟩,
  ⟨``IntegralProbe.Repair.le_scalar, #[``Regulation.Samples.diagonal_gauge]⟩,
  ⟨``Regulation.Samples.diagonal_gauge, #[
    ``Regulation.Samples.TreeFrame.globalcomm, ``LogPartition.diagonalize]⟩,
  ⟨``Regulation.Samples.TreeFrame.globalcomm, #[``Regulation.Samples.FrequencyPath.commroot]⟩,
  ⟨``Regulation.Samples.FrequencyPath.commroot, #[``Regulation.Samples.FrequencyPath.loopcomm]⟩,
  ⟨``Regulation.Samples.FrequencyPath.loopcomm, #[``IntegralProbe.Maximizing.fourier_transport]⟩,
  ⟨``IntegralProbe.Maximizing.fourier_transport, #[``IntegralProbe.Maximizing.probe]⟩,
  ⟨``IntegralProbe.Maximizing.probe, #[``IntegralProbe.SmoothProblem.residual_small]⟩,
  ⟨``IntegralProbe.SmoothProblem.residual_small, #[
    ``IntegralProbe.Directions.second_moment_lower]⟩,
  ⟨``IntegralProbe.Directions.second_moment_lower, #[
    ``IntegralProbe.Directions.signed_shift_lower, ``IntegralProbe.Directions.signed_scale]⟩,
  ⟨``IntegralProbe.Directions.signed_shift_lower, #[``IntegralProbe.Directions.integrated_shifts]⟩,
  ⟨``corollary_two, #[``strong_eligible, ``pure_support_criterion]⟩,
  ⟨``necessary_ranks, #[``strong_eligible]⟩,
  ⟨``corollary_three, #[``strong_eligible, ``StrongAt.add]⟩,
  ⟨``corollary_four, #[``strong_eligible, ``blockEF_add_tail, ``StrongAt.add, ``EC_single]⟩,
  ⟨``corollary_four_correlated, #[``strong_eligible, ``peel_many, ``peel]⟩,
  ⟨``corollary_four_operational, #[``corollary_four, ``Preparation.operational_eq]⟩,
  ⟨``corollary_four_correlated_operational, #[
    ``corollary_four_correlated, ``Preparation.operational_eq]⟩,
  ⟨``corollary_five_local, #[``strong_eligible, ``fixed_with_mutual]⟩,
  ⟨``corollary_five_fixed, #[``strong_eligible]⟩,
  ⟨``corollary_five, #[``strong_eligible, ``capacity_limit]⟩
]

def checkPaths (g : NameMap (Array Name)) (tests : Array Checkpoint) :
    Elab.Command.CommandElabM Nat := do
  let mut total : Nat := 0
  for step in tests do
    unless g.contains step.root do throwError "Unknown proof {step.root}"
    let refs := reachable g step.root
    for n in step.required do
      if n == step.root || !refs.contains n then
        throwError "Missing proof dependency from {step.root} to {n}"
      total := total + 1
  return total

set_option maxHeartbeats 40000000 in
run_cmd do
  let env ← getEnv
  let g := bodyGraph env
  let total ← checkPaths g checkpoints
  let proofCount ← checkPaths (bodyGraph env true) theoremPaths
  let main := reachable g ``strong_eligible
  for n in separateResults do
    if main.contains n then
      throwError "Unexpected proof dependency from strong_eligible to {n}"
  let moe := reachable g ``corollary_two
  for n in #[``StrongChannel.minimum, ``StrongChannel.communication, ``corollary_five] do
    if moe.contains n then throwError "Unexpected proof dependency from corollary_two to {n}"
  for root in #[``corollary_four, ``corollary_four_correlated,
      ``corollary_four_operational, ``corollary_four_correlated_operational] do
    if (reachable g root).contains ``cost_product then
      throwError "Corollary 4 should use Theorem 1 on each copy."
  logInfo m!"Verified {total} dependencies from {checkpoints.size} results."
  logInfo m!"Verified {proofCount} paths using theorem bodies alone."
  logInfo m!"Checked the separation of {separateResults.size} auxiliary results from Theorem 1."
  logInfo "Checked the use of the pure-input argument for Corollary 2."

end Verification
