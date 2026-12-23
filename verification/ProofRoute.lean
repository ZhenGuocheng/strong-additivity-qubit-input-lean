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

/-- Project-local constants occurring in proof and definition bodies.
This excludes the types of declarations, module imports and documentation. -/
def bodyGraph (env : Environment) : NameMap (Array Name) := Id.run do
  let mut project : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`StrongAdditivity).isPrefixOf mod do continue
    for c in data.constants do
      project := project.insert c.name
  let mut graph : NameMap (Array Name) := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`StrongAdditivity).isPrefixOf mod do continue
    for c in data.constants do
      let refs := match c.value? (allowOpaque := true) with
        | some e => e.getUsedConstants.filter fun n => project.contains n
        | none => #[]
      graph := graph.insert c.name refs
  return graph

/-- Traverse the graph of references in elaborated bodies, starting at a theorem. -/
def reachable (g : NameMap (Array Name)) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut todo := [root]
  -- Each project declaration enters the stack at most once.
  for _ in [:g.size] do
    let n :: ns := todo | break
    todo := ns
    for m in g.getD n #[] do
      if !seen.contains m then
        seen := seen.insert m
        todo := m :: todo
  return seen

/-- One theorem and the results that must occur in its derivation. -/
structure Checkpoint where
  root : Name
  required : Array Name

def checkpoints : Array Checkpoint := #[
  -- Theorem 1 and the two reductions
  ⟨``strong_eligible, #[
    ``strongAt_of_eligible, ``two_block, ``upper_two_pure]⟩,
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
    ``IntegralProbe.Pressure.phase, ``IntegralProbe.gradient_bound, ``IntegralProbe.schur_integral]⟩,
  ⟨``six_block_matrix, #[
    ``sixBlock_iff_matrix, ``six_block, ``scalar_maximum]⟩,
  ⟨``two_block_matrix, #[
    ``twoBlock_iff_matrix, ``two_block, ``scalar_maximum]⟩,

  -- Section S4. First variation, two copies, and the integrated square
  ⟨``IntegralProbe.Maximizing.probe, #[
    ``IntegralProbe.residual_probes, ``IntegralProbe.make_problem,
    ``IntegralProbe.SmoothProblem.residual_small]⟩,
  ⟨``IntegralProbe.make_problem, #[
    ``IntegralProbe.Maximizing.exact_level, ``IntegralProbe.smooth_truncations,
    ``IntegralProbe.smoothed_functional, ``IntegralProbe.sign_gram_bounds,
    ``IntegralProbe.sign_loss]⟩,
  ⟨``IntegralProbe.SmoothProblem.residual_small, #[
    ``IntegralProbe.SmoothProblem.station_norm, ``IntegralProbe.SmoothProblem.first_pair,
    ``IntegralProbe.Directions.second_moment_lower]⟩,
  ⟨``IntegralProbe.SmoothProblem.station_norm, #[
    ``IntegralProbe.SmoothProblem.gradient_norm, ``IntegralProbe.averaged_gradient_bound,
    ``Imaginary.dilation_holder, ``RelativeLog.row_log, ``RelativeLog.col_log]⟩,
  ⟨``IntegralProbe.Directions.second_moment_lower, #[
    ``IntegralProbe.Directions.integrate_lower, ``IntegralProbe.Directions.kernel_identity,
    ``IntegralProbe.Directions.measured_bound, ``IntegralProbe.Directions.expmoment,
    ``kernel_integral_half]⟩,
  ⟨``IntegralProbe.Directions.integrate_lower, #[
    ``IntegralProbe.Directions.coefficient_bound,
    ``IntegralProbe.UniformExpansion.integrate_profile, ``GainMap.flux_fourth,
    ``Shear.integrate_fourth]⟩,
  ⟨``IntegralProbe.Directions.measured_bound, #[
    ``IntegralProbe.Directions.omega_integral, ``IntegralProbe.signed_estimate,
    ``IntegralProbe.MomentRule.variation_estimate, ``IntegralProbe.MomentRule.difference_integral,
    ``IntegralProbe.MomentRule.exp_integrable, ``IntegralProbe.measurable_spectral,
    ``IntegralProbe.Directions.joint_half, ``IntegralProbe.Directions.block_half]⟩,
  ⟨``IntegralProbe.Directions.shift_integral, #[
    ``IntegralProbe.Directions.kernel_lower, ``IntegralProbe.Directions.omega_integral]⟩,
  ⟨``IntegralProbe.Directions.second_integral, #[
    ``IntegralProbe.Directions.omega_second, ``IntegralProbe.Directions.omega_integral]⟩,
  ⟨``IntegralProbe.Directions.expmoment, #[
    ``IntegralProbe.MomentRule.variation_le, ``IntegralProbe.MomentRule.half_integral,
    ``IntegralProbe.Directions.half_sum]⟩,

  -- Section S5. Derivative commutators and Fourier transport
  ⟨``IntegralProbe.Maximizing.fourier_transport, #[
    ``IntegralProbe.smallcomm, ``IntegralProbe.uniform_transform, ``IntegralProbe.remove_windows,
    ``IntegralProbe.Harmonic.multipliers_lower, ``IntegralProbe.Harmonic.transform_beta]⟩,
  ⟨``IntegralProbe.smallcomm, #[
    ``IntegralProbe.Maximizing.probe, ``IntegralProbe.derivative_formula,
    ``IntegralProbe.derivative_error, ``IntegralProbe.row_derivative,
    ``IntegralProbe.col_derivative]⟩,
  ⟨``IntegralProbe.Maximizing.fourier_uniform, #[
    ``IntegralProbe.Maximizing.fourier_transport]⟩,

  -- Section S6. Single-cycle loops, logarithmic bins and diagonalization
  ⟨``IntegralProbe.Repair.le_scalar, #[
    ``IntegralProbe.Repair.maximizing, ``Regulation.Samples.diagonal_gauge,
    ``IntegralProbe.mass_convergence, ``IntegralProbe.objective_convergence,
    ``IntegralProbe.direct_upper]⟩,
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
    ``CentralFamily.common_basis, ``weighted_interpolation]⟩,

  -- Corollaries and examples
  ⟨``corollary_two, #[
    ``eligible_channel, ``StrongChannel.minimum, ``Smin_product_le, ``msw_roof, ``two_block,
    ``upper_two_pure]⟩,
  ⟨``pure_witness, #[
    ``necessary_pure, ``violation_supports, ``eligible_lift_iff, ``lift_left, ``lift_right]⟩,
  ⟨``corollary_three, #[
    ``strong_at, ``EF_subadditive]⟩,
  ⟨``corollary_four, #[
    ``EC_eligible, ``EC_add, ``EC_single, ``EC_unit_partner, ``blockEF_add, ``EC_limit]⟩,
  ⟨``corollary_four_correlated, #[
    ``EC_correlated, ``peel_many, ``blockEF_correlated, ``EC_limit]⟩,
  ⟨``corollary_five_local, #[
    ``fixed_with_mutual, ``fixedChi_on_support, ``fixedChi_strong, ``msw_parallel, ``msw_roof,
    ``mutual_nonneg]⟩,
  ⟨``corollary_five, #[
    ``StrongChannel.communication, ``StrongChannel.chi_add, ``StrongChannel.capacity_add,
    ``StrongChannel.blockChi_add, ``capacity_unit_partner, ``capacity_limit]⟩,
  ⟨``RankThree.counterexample, #[
    ``RankThree.bell_measurement, ``RankThree.projection_identity, ``RankThree.formation_DF,
    ``RankThree.minimum_excess]⟩,
  ⟨``Qutrit.first_npt, #[
    ``Qutrit.triangular_schur, ``Qutrit.schur_diagonals]⟩,
  ⟨``Qutrit.second_npt, #[
    ``Qutrit.second_minor, ``Qutrit.second_complement_minor, ``Qutrit.pair_eigenvector]⟩
]

/-- Other estimates in the library that are separate from the proof of Theorem 1. -/
def separateResults : Array Name := #[
  ``scalar_test, ``diagonal_ensemble, ``six_of_scalar, ``compare_curves,
  ``Regulation.Samples.Hypotheses.diagonal_limit, ``twoBlock_of_cycle, ``sixBlock_of_cycle,
  ``trial_cubic, ``IntegralProbe.tests_exist, ``IntegralProbe.smooth_tests, ``kl_bound
]

set_option maxHeartbeats 20000000 in
run_cmd do
  let g := bodyGraph (← getEnv)
  let mut total : Nat := 0
  for step in checkpoints do
    unless g.contains step.root do throwError "Unknown proof {step.root}"
    let refs := reachable g step.root
    for n in step.required do
      if n == step.root || !refs.contains n then
        throwError "Missing proof dependency from {step.root} to {n}"
      total := total + 1
  let main := reachable g ``strong_eligible
  for n in separateResults do
    if main.contains n then
      throwError "Unexpected proof dependency from strong_eligible to {n}"
  logInfo m!"Verified {total} dependencies from {checkpoints.size} results."
  logInfo m!"Checked the separation of {separateResults.size} auxiliary results from Theorem 1."

end Verification
