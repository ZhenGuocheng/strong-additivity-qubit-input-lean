# Paper index

[Proof guide](./README.md) · [TeX source](https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex) · [Proof dependencies](../verification/ProofRoute.lean)

The tables follow the source order. Each of the 111 labels links to its location in the pinned TeX file. The right column links to definitions and proofs in the namespace `StrongAdditivity`. Some formulas use several declarations. Section labels and figures point to the relevant part of the argument. The [additional statements](#additional-statements-in-the-text) table contains 91 source locations for unlabelled steps.

The [paper statements](./PaperStatements.lean) use spectral entropy, the entire finite-ensemble value sets, and the range of the density matrix. A pure input of zero probability may lie outside the image of an isometry. [Ensemble transport](./PositiveEnsembles.lean) restricts to positive labels and preserves the average state and every weighted objective.

The theorem statements cover the two rank conditions separately. For entanglement cost the [operational formula](./OperationalCost.md) and [comparison for arbitrary marginals](./MarginalCost.md) have separate proofs. Corollary 4 applies Theorem 1 one copy at a time.

## Main results and consequences

| Source label | Statement or step | Lean |
| --- | --- | --- |
| [`sec:intro`][p103] | Channel entropy and the qubit-input theorem | [`Smin`](./Inputs.lean#L28) · [`qubit_minimum`](./RankConsequences.lean#L28) |
| [`eq:min`][p106] | The minimum is attained on a pure input | [`Smin`](./Inputs.lean#L28) · [`pure_minimizer`](./Inputs.lean#L65) · [`Paper.minOut`](./PaperStatements.lean#L67) · [`Paper.min_eq`](./PaperStatements.lean#L69) · [`Paper.pure_min`](./PaperStatements.lean#L72) |
| [`eq:gap`][p122] | Strict violation for a given input | [`Violation`](./Witness.lean#L20) · [`failure_iff_entangled`](./EntangledWitness.lean#L31) |
| [`sec:theorem`][p177] | Either rank condition is sufficient | [`Eligible`](./Support.lean#L120) · [`strong_eligible`](./TwoRow.lean#L42) |
| [`eq:ranks`][p183] | Dimension of the support and the attained maximum over nonzero vectors | [`rank_eq_dim`](./Support.lean#L21) · [`rank_left`](./Support.lean#L105) · [`upperRank_state`](./RankMaxima.lean#L30) · [`upperRank_le`](./RankMaxima.lean#L38) · [`Paper.ranks`](./PaperStatements.lean#L44) · [`Paper.ranks_iff`](./PaperStatements.lean#L49) |
| [`eq:roof`][p196] | The pure-state convex roof and an optimal finite ensemble | [`EF`](./Formation.lean#L46) · [`roof_attained`](./Roof.lean#L95) · [`EF_attained`](./Formation.lean#L48) · [`Paper.spectral`](./PaperStatements.lean#L18) · [`Paper.formationValues`](./PaperStatements.lean#L21) · [`Paper.formation_min`](./PaperStatements.lean#L26) · [`Paper.form_eq`](./PaperStatements.lean#L42) |
| [`thm:main`][p209] | Theorem 1 for arbitrary correlated states | [`strong_eligible`](./TwoRow.lean#L42) · [`Paper.theorem_one`](./PaperStatements.lean#L61) |
| [`eq:ssa`][p217] | The crossed partition and both branches | [`groupPairs`](./Wires.lean#L33) · [`strong_rank_two`](./RankBranches.lean#L17) · [`strong_upper_two`](./TwoRow.lean#L31) |
| [`sec:channels`][p259] | Maximum pure output rank and the images of the two Schmidt supports | [`maxOutputRank_attained`](./RankMaxima.lean#L72) · [`maxOutputRank_image`](./RankMaxima.lean#L86) · [`lifted_schmidt_supports`](./PureDilation.lean#L31) |
| [`cor:moe`][p273] | Corollary 2 including restrictions on every pure witness | [`corollary_two`](./MainResults.lean#L93) · [`pure_witness`](./WitnessResults.lean#L15) · [`Paper.cor_two`](./PaperStatements.lean#L81) |
| [`eq:moe`][p275] | Minimum output entropy equality with arbitrary partner | [`pure_support_criterion`](./SchmidtBounds.lean#L16) · [`minimum_by_supports`](./SchmidtBounds.lean#L59) · [`corollary_two`](./MainResults.lean#L93) |
| [`eq:necessary`][p279] | Schmidt supports, two image-rank tests and the dimension bounds for both dilations | [`necessary_ranks`](./SchmidtBounds.lean#L34) · [`pure_witness`](./WitnessResults.lean#L15) · [`witness_dimensions`](./WitnessResults.lean#L36) · [`counterexample_dimensions`](./WitnessResults.lean#L42) · [`Paper.cor_two_witness`](./PaperStatements.lean#L175) |
| [`sec:cor`][p327] | Applying the rank condition to one copy at a time | [`peel_many`](./Peeling.lean#L72) · [`StrongChannel.blockChi_add_tail`](./Capacity.lean#L49) |
| [`cor:ef`][p340] | Corollary 3 for bipartite products | [`corollary_three`](./MainResults.lean#L99) · [`Paper.cor_three`](./PaperStatements.lean#L87) |
| [`eq:ef`][p342] | Upper bound by product ensembles and matching lower bound | [`EF_subadditive`](./Strong.lean#L98) · [`StrongAt.add`](./Criteria.lean#L18) |
| [`eq:costproduct`][p361] | The product-of-marginals comparison for every four-party state | [`cost_product`](./CostProduct.lean#L20) · [`cost_product_operational`](./OperationalResults.lean#L32) · [`MarginalCost.identical`](./CostComparison.lean#L48) · [`MarginalCost.crossed_cost`](./CostSwap.lean#L65) |
| [`cor:ec`][p372] | Corollary 4 for products and for correlated extensions | [`corollary_four`](./MainResults.lean#L104) · [`corollary_four_correlated`](./MainResults.lean#L109) · [`corollary_four_operational`](./OperationalResults.lean#L17) · [`corollary_four_correlated_operational`](./OperationalResults.lean#L26) · [`Paper.cor_four`](./PaperStatements.lean#L94) · [`Paper.cor_four_extension`](./PaperStatements.lean#L101) |
| [`eq:ec`][p374] | Finite-copy equality, the limit and the one-dimensional factor | [`blockEF_add`](./Peeling.lean#L109) · [`EC_add`](./EntanglementCost.lean#L49) · [`EC_unit_partner`](./EntanglementCost.lean#L74) · [`EC_single`](./EntanglementCost.lean#L94) |
| [`eq:msw`][p441] | The convex-roof identity for the fixed input | [`msw_roof`](./Inputs.lean#L94) · [`msw`](./Inputs.lean#L117) · [`Paper.ensemble_bijection`](./PositiveEnsembles.lean#L41) |
| [`cor:holevo`][p449] | Corollary 5 for local and global hypotheses | [`corollary_five_local`](./MainResults.lean#L126) · [`corollary_five`](./MainResults.lean#L146) · [`Paper.cor_five_local`](./PaperStatements.lean#L141) · [`Paper.cor_five_all`](./PaperStatements.lean#L190) |
| [`eq:fixed`][p451] | Fixed average input, with and without the mutual information term | [`fixed_with_mutual`](./MainResults.lean#L114) · [`corollary_five_local`](./MainResults.lean#L126) · [`Paper.fixedValues`](./PaperStatements.lean#L107) · [`Paper.fixed_max`](./PaperStatements.lean#L112) · [`Paper.fixed_eq`](./PaperStatements.lean#L130) |
| [`eq:chi`][p457] | Maximization and the reverse bound from product ensembles | [`StrongChannel.chi_add`](./ChiAdditivity.lean#L41) · [`chi_superadd`](./ChiAdditivity.lean#L34) · [`Paper.one_use`](./PaperStatements.lean#L133) · [`Paper.optimal_eq`](./PaperStatements.lean#L153) |
| [`eq:cap`][p459] | Finite-length identity, HSW limit and specialization to the unit channel | [`eligible_block_chi`](./MainResults.lean#L139) · [`capacity_limit`](./Capacity.lean#L26) · [`capacity_unit_partner`](./Capacity.lean#L120) · [`corollary_five`](./MainResults.lean#L146) · [`Paper.cor_five`](./PaperStatements.lean#L156) |

## Proof overview and examples

| Source label | Statement or step | Lean |
| --- | --- | --- |
| [`sec:idea`][p499] | Pure-state reduction, arbitrary orthonormal frame and channel interpretation | [`strong_of_pure_on_support`](./Strong.lean#L42) · [`expand_in`](./Expansion.lean#L58) · [`rank_expansion`](./Expansion.lean#L107) · [`qubit_input_reference`](./ChannelInterpretation.lean#L55) |
| [`eq:two`][p515] | Coefficient expansion, weights and off-diagonal costs | [`combine_eq`](./Blocks.lean#L104) · [`block_weight`](./Blocks.lean#L53) · [`blockCost_trace`](./Blocks.lean#L85) |
| [`eq:retain`][p520] | Retention of the mean from the chosen measurement | [`retained_matrices`](./FrameRetention.lean#L53) · [`rank_two_in_frame`](./FrameRetention.lean#L23) · [`retained_two`](./MainResults.lean#L19) · [`EF_le_retained`](./Branches.lean#L108) |
| [`fig:cycle`][p614] | The two alternating cycles and their cut trees | [`pair_cycle`](./Orbits.lean#L27) · [`hex_cycle`](./Orbits.lean#L33) · [`cut_tree`](./CutCycle.lean#L87) |
| [`sec:scope`][p617] | Independence of the two rank hypotheses and the examples | [`Qutrit.independence`](./QutritIndependence.lean#L97) · [`Qutrit.minimum_equalities`](./QutritExamples.lean#L18) · [`Qutrit.communication_equalities`](./QutritExamples.lean#L24) |
| [`fig:proof-structure`][p1000] | Dependencies of Theorem 1 and its consequences | [`strong_eligible`](./TwoRow.lean#L42) · [`upper_via_classification`](./ClassifiedReduction.lean#L21) · [`best_eq_fixed`](./ContinuousScalar.lean#L32) |

## S1. Pure states and the rank of the marginal

| Source label | Statement or step | Lean |
| --- | --- | --- |
| [`sup:reduction`][p1016] | Restriction to the support of the average, then convexity on both marginals | [`Law.supp_le_mix`](./Inheritance.lean#L18) · [`strong_of_pure_on_support`](./Strong.lean#L42) · [`EF_convex`](./Formation.lean#L58) |
| [`lem:scalar`][p1059] | Lemma S1 in its two cost classes | [`two_block`](./CycleClosure.lean#L11) · [`six_block`](./CycleClosure.lean#L18) |
| [`eq:objective`][p1070] | Rectangular and scalar objectives | [`J₀`](./Objective.lean#L13) · [`Jscalar`](./Objective.lean#L17) · [`J₀_eq`](./Objective.lean#L21) · [`Jscalar_eq`](./Objective.lean#L33) |
| [`eq:scalar`][p1075] | A maximizer independent of block dimensions | [`two_block_matrix`](./CycleClosure.lean#L24) · [`six_matrix_unit`](./CycleClosure.lean#L27) · [`six_block_matrix`](./SixMatrix.lean#L11) |
| [`eq:affine`][p1116] | The penalized roof and the Hermitian supporting functional | [`penalized`](./Scalar.lean#L57) · [`klRoof`](./Scalar.lean#L60) · [`roof_support`](./RoofSupporting.lean#L45) · [`kl_support`](./LogCharge.lean#L14) |
| [`eq:kl`][p1142] | Logarithmic cost and the relative-entropy refinement | [`logCharge_scalar`](./LogCharge.lean#L40) · [`logCharge_blocks`](./LogCharge.lean#L46) · [`supported_kl`](./AffineKL.lean#L14) · [`retained_kl_rank_two`](./MainResults.lean#L61) · [`rank_two_in_frame`](./FrameRetention.lean#L23) |
| [`sup:three`][p1164] | Failure of the specified three-outcome bound with an exact entropy gap | [`RankThree.minimum_BE`](./ThreeFailure.lean#L30) · [`RankThree.minimum_excess`](./ThreeFailure.lean#L39) · [`RankThree.counterexample`](./RankThreeExample.lean#L22) |

## S2. The rank of vectors in the support

| Source label | Statement or step | Lean |
| --- | --- | --- |
| [`sup:structure`][p1222] | Reduction to the local supports and classification | [`restrict_local`](./RestrictLocal.lean#L38) · [`upper_via_classification`](./ClassifiedReduction.lean#L21) |
| [`lem:class`][p1237] | Lemma S2 for full local supports | [`support_classification`](./ExactClassification.lean#L71) · [`reduced_classification`](./ExactClassification.lean#L60) · [`full_local_cases`](./ClassifiedReduction.lean#L10) |
| [`eq:star`][p1240] | One row and one column in local bases | [`UnitaryCross`](./UnitaryCross.lean#L31) · [`unitary_cross`](./UnitaryCross.lean#L35) · [`UnitaryCross.cross`](./SupportForms.lean#L30) · [`mixed_star`](./MixedStar.lean#L26) |
| [`lem:six`][p1310] | Lemma S3 for independent row and column block sizes | [`six_blocks`](./SixSigns.lean#L36) · [`Paper.six_blocks_dependent`](./BlockPadding.lean#L71) |
| [`eq:six`][p1315] | Prescribed moduli, allowed signs and the zero-block limit | [`Six.prescribed_moduli`](./PrescribedModuli.lean#L38) · [`Six.positive_approximation`](./NormalizedTuples.lean#L14) · [`six_blocks`](./SixSigns.lean#L36) · [`signed_max_moduli`](./ModuliCone.lean#L36) |
| [`eq:filtered`][p1350] | The scaled alternating support | [`EdgeWeights.scaled`](./Cycle.lean#L122) · [`filtered_of_six`](./EdgeSplit.lean#L91) · [`strong_scaled_of_six`](./EdgeSplit.lean#L95) |
| [`sup:curvature`][p1378] | Upper support on the nonnegative cone and the fixed-modulus estimate | [`Six.closed_concave`](./ClosedGain.lean#L46) · [`Six.support_gain`](./SupportGain.lean#L46) · [`Six.supporting_scalar`](./SupportingModuli.lean#L14) |
| [`eq:curvfun`][p1391] | The gain functional on the six squared moduli | [`gainAt`](./Gain.lean#L15) · [`gain_formula`](./GainScaling.lean#L29) |
| [`eq:xlogx`][p1445] | Improper integral for the entropy summand and the determinant ratio | [`Six.xlogx`](./EntropyIntegral.lean#L54) · [`Six.det_ratio`](./LogDeterminant.lean#L45) |
| [`eq:diffLog`][p1470] | Resolvent integrals and the inverse logarithmic derivative | [`Six.Axes.differential_integral`](./MeanIntegrals.lean#L37) · [`Six.Axes.omega_integral`](./MeanIntegrals.lean#L52) · [`Six.Axes.omega_L`](./MeanOperators.lean#L42) |
| [`eq:curv`][p1509] | Second derivative on an interior line | [`Six.Moving.curv`](./GainVariation.lean#L17) · [`Six.Axes.curvature_nonpos`](./ColumnPenalty.lean#L36) |
| [`eq:dot`][p1516] | Expansion of the derivative pairing by columns | [`Six.column_dot`](./ColumnDot.lean#L18) · [`Six.dot`](./ColumnCauchy.lean#L21) |
| [`eq:column`][p1521] | Column inequality and the Hessian estimate | [`Six.Axes.column_augmented`](./ColumnEstimate.lean#L17) · [`Six.Axes.column`](./ColumnEstimate.lean#L38) · [`Six.Axes.hessian_bound`](./ColumnCauchy.lean#L48) |
| [`eq:skew`][p1568] | Second variation along phases and the skew operator inequality | [`Six.Axes.skew_hessian`](./SkewCurvature.lean#L45) · [`Six.Axes.skew`](./SkewInversion.lean#L37) |
| [`eq:logmean`][p1586] | Comparison with the logarithmic mean | [`Six.mean_geometric`](./MeanComparison.lean#L36) · [`Six.Axes.logmean`](./MeanGap.lean#L42) |
| [`eq:wedge`][p1613] | Column maps in exterior coordinates and the operator estimate | [`Six.Axes.wedge_eq`](./WedgeForm.lean#L48) · [`Six.Axes.wedge`](./WedgeForm.lean#L55) · [`Six.Axes.wedge_cs`](./WedgeCauchy.lean#L47) |

## S3. Regularization and Gram comparison

| Source label | Statement or step | Lean |
| --- | --- | --- |
| [`sup:setup`][p1646] | The regularized variational problem over all finite square sizes | [`Ordering`](./ProbeOrdering.lean#L14) · [`objective`](./IntegralScore.lean#L19) · [`delta`](./UniformDelta.lean#L22) |
| [`eq:Fs`][p1698] | Gain for an orthogonal coefficient map | [`GainMap`](./GainMap.lean#L21) · [`GainMap.value`](./GainMap.lean#L48) |
| [`eq:flags`][p1721] | Unit flags, the two Gram bounds, compression to the ranges and continuity | [`flagged`](./FlagVector.lean#L19) · [`both_frames`](./SVDFlag.lean#L22) · [`invertible_on_ranges`](./SVDFlag.lean#L41) · [`OrthogonalMap.flag_uniform`](./FlagUniform.lean#L38) · [`Paper.conditional_continuity`](./PaperContinuity.lean#L96) |
| [`eq:penalty`][p1755] | Both ordered terms of each link with the singular density | [`density`](./PenaltyDensity.lean#L16) · [`penalty`](./PenaltyScore.lean#L16) · [`penalty_link`](./LinkTotal.lean#L29) |
| [`eq:mix`][p1761] | Sharp trace bound, including singular matrices and zero traces | [`Paper.exact_mix`](./MixingBounds.lean#L19) · [`Paper.logarithmic_mix`](./MixingBounds.lean#L49) · [`Paper.tail_from_mix`](./PaperEntropy.lean#L32) |
| [`eq:rprobe`][p1778] | Row probe in triangular form | [`rowMap`](./ProbeMaps.lean#L14) · [`row_form`](./ProbeProducts.lean#L32) · [`row_gain`](./ProbeObjective.lean#L25) |
| [`eq:cprobe`][p1780] | Column probe and its Gram matrix | [`colMap`](./ProbeMaps.lean#L20) · [`col_form`](./ProbeProducts.lean#L37) · [`col_gain`](./ProbeObjective.lean#L29) |
| [`eq:reg`][p1790] | The continuous homogeneous objective | [`objective`](./IntegralScore.lean#L19) · [`objective_scale`](./ContinuousScaleLaw.lean#L80) · [`objective_cont`](./IntegralContinuity.lean#L86) |
| [`eq:close`][p1797] | Uniform error over all block sizes | [`full_error`](./UniformRegulation.lean#L39) · [`delta_bounds`](./UniformDelta.lean#L38) · [`totalError_limit`](./UniformRegulation.lean#L21) · [`Paper.continuity_limit`](./PaperContinuity.lean#L89) |
| [`sup:compare`][p1868] | Common kernels, exact maximizers, and repair | [`Attains.kernels`](./KernelRanks.lean#L40) · [`invertible_max`](./ContinuousMaximum.lean#L41) · [`samples_from_maxima`](./RepairedSequence.lean#L50) |
| [`eq:T`][p1939] | The two reciprocal parts of the integral over the positive half-line | [`gradient`](./PenaltyGradient.lean#L19) · [`gradient_half_line`](./UnfoldGradient.lean#L17) |
| [`eq:Tbound`][p1956] | Uniform operator bound for the gradient | [`gradient_nonneg`](./PenaltyGradient.lean#L53) · [`gradient_bound`](./GradientBound.lean#L25) |
| [`eq:band`][p1971] | Symmetric phase variation on a spectral band | [`band_variation`](./BandVariation.lean#L35) · [`Pressure.phase`](./LinkPressure.lean#L41) · [`PhaseBound.band`](./PhaseBand.lean#L20) |
| [`eq:framelow`][p1990] | Row and column lower bounds in both orientations | [`flagged_lower`](./FlagFloor.lean#L69) · [`Lower`](./ProbeGram.lean#L15) · [`row_lower`](./ShearGram.lean#L82) · [`col_lower`](./ShearGram.lean#L86) · [`Paper.probe_lower`](./ParameterRanges.lean#L17) |
| [`eq:resM`][p2033] | Resolvent identity tested against positive matrices | [`gradient_resolvent`](./GradientResolvent.lean#L36) · [`core_mono`](./ResolventCore.lean#L37) · [`core_growth`](./ResolventCore.lean#L44) |
| [`eq:tau`][p2078] | The trace inequality at a prescribed scale | [`tau_bound`](./GradientSlab.lean#L51) · [`trace_log_lower`](./LogarithmicSlope.lean#L33) |
| [`eq:tail`][p2113] | Exponential decay of the excess trace | [`exponential_tau`](./ExponentialTail.lean#L31) · [`Pressure.tail`](./MaximizerTail.lean#L28) · [`Attains.tails`](./MaximizerTail.lean#L40) |
| [`eq:Vef`][p2132] | Polar connectors for the two types of link | [`connector`](./ModularTransport.lean#L36) · [`connector_eq`](./LinkTailCost.lean#L37) |
| [`eq:repair`][p2138] | Convergence for R > 2 and the trace estimate for R ≥ 4 | [`Paper.repair_trace_rate`](./TraceRepairRate.lean#L13) · [`repairStep`](./RepairFixedPoint.lean#L30) · [`repair_fixed`](./RepairFixedPoint.lean#L48) · [`repair_contraction`](./RepairTraceNorm.lean#L33) · [`repair_trace`](./TotalRepair.lean#L15) · [`Paper.repair_all`](./ParameterRanges.lean#L32) |
| [`eq:compare`][p2158] | Repair with fixed polar unitaries and comparable Grams | [`repair_sample`](./RepairedSequence.lean#L23) · [`samples_from_maxima`](./RepairedSequence.lean#L50) · [`Repair.limits`](./RepairLimits.lean#L19) |

## S4. Variation across two copies

| Source label | Statement or step | Lean |
| --- | --- | --- |
| [`sup:var`][p2166] | Two-copy variations for the original probe operators | [`Maximizing.probe`](./IntegralResidual.lean#L24) · [`Repair.probe`](./RepairOptimal.lean#L62) |
| [`eq:compat`][p2177] | Families of row and column actions and their uniform estimates | [`LinkActions`](./LinkActions.lean#L19) · [`UniformActions`](./UniformActions.lean#L42) |
| [`eq:module`][p2188] | Actions on the combined block and its adjoint | [`RowSupport.lift`](./LabelLifts.lean#L27) · [`Respects.combine_act`](./LabelAction.lean#L41) · [`Respects.combine_adjAct`](./LabelAction.lean#L53) |
| [`lem:probe`][p2201] | Lemma S4 after repair | [`Repair.probe`](./RepairOptimal.lean#L62) · [`Repair.uniform_probe`](./RepairOptimal.lean#L73) · [`Paper.real_scales`](./UniformScales.lean#L20) |
| [`eq:probe`][p2205] | Integrated squares on the selected orientations | [`squared_probe`](./ResidualProbes.lean#L19) · [`residual_probes`](./ResidualProbes.lean#L39) · [`Maximizing.probe`](./IntegralResidual.lean#L24) |
| [`eq:grad`][p2219] | First derivative and the relative logarithm | [`defect`](./BlockVariation.lean#L19) · [`firstForm`](./AverageDerivative.lean#L18) · [`averaged_gradient_bound`](./AverageDerivative.lean#L62) · [`Imaginary.dilation_holder`](./DilationHolder.lean#L27) · [`deriv_blockGain`](./BlockVariation.lean#L38) |
| [`eq:Jl`][p2311] | Signed regularization of the ordered penalty and the adjusted cost | [`smoothed`](./SignAverage.lean#L46) · [`adjustedCost`](./IntegralCost.lean#L18) · [`smooth_dominated`](./SignScore.lean#L69) · [`smoothed_functional`](./SmoothedFunctional.lean#L36) |
| [`eq:chooseell`][p2341] | The joint error and the eventual exact choice of the scale | [`jointError`](./ChosenLevel.lean#L36) · [`real_level`](./RealLevel.lean#L15) · [`choose_level`](./ChosenLevel.lean#L59) · [`Repair.paper_level`](./RepairOptimal.lean#L24) |
| [`eq:nearly`][p2352] | Near maximality and the estimate uniform over unit directions | [`smooth_near`](./SignScore.lean#L75) · [`SmoothProblem.gradient_norm`](./GradientNorm.lean#L21) |
| [`eq:sm`][p2367] | Left and right logarithmic products and their residual | [`GainMap.leftLog`](./LogResidual.lean#L19) · [`GainMap.rightLog`](./LogResidual.lean#L22) · [`GainMap.residual`](./LogResidual.lean#L25) |
| [`eq:factors`][p2372] | The compact factors, row and column probes, and signed concatenation | [`flagged_factorization`](./SVDFlag.lean#L35) · [`row_form`](./ProbeProducts.lean#L32) · [`col_form`](./ProbeProducts.lean#L37) · [`sign_form`](./PaddedGram.lean#L23) · [`sign_column`](./LabelInverses.lean#L46) |
| [`eq:rel`][p2413] | Both relative logarithms on the used ranges, with original probe amplitudes | [`RelativeLog.Estimates`](./PaperComparison.lean#L26) · [`RelativeLog.range_log`](./RangeLog.lean#L62) · [`RelativeLog.both_sides`](./PaperComparison.lean#L69) · [`IntegralProbe.component_estimates`](./ComponentEstimates.lean#L111) |
| [`eq:station`][p2442] | Dual-norm estimate from the two actions | [`first_row`](./FirstActions.lean#L21) · [`first_col`](./FirstActions.lean#L32) · [`left_replacement`](./FirstActions.lean#L44) · [`SmoothProblem.station_norm`](./StationNorm.lean#L21) · [`IntegralProbe.station_size`](./LogarithmicMoment.lean#L102) |
| [`eq:firstpair`][p2448] | The first pairing after averaging | [`SmoothProblem.first_pair`](./SmoothStationarity.lean#L73) |
| [`eq:trial`][p2459] | Two copies at relative scale with an off-diagonal perturbation | [`trialTuple`](./TrialZero.lean#L31) |
| [`eq:schurdet`][p2483] | The determinant and logarithmic integral for the trial | [`Shear.complement`](./TrialComplement.lean#L21) · [`Shear.det_real`](./TrialDeterminant.lean#L38) · [`Shear.trial_log`](./TrialDeterminant.lean#L42) |
| [`eq:B`][p2497] | Second-order coefficient after taking the average | [`secondForm`](./SecondCoefficient.lean#L17) · [`UniformExpansion.integrate_profile`](./UniformExpansion.lean#L49) |
| [`eq:Bbound`][p2526] | Uniform lower bound for the second-order coefficient | [`Shear.integrate_fourth`](./TrialWeights.lean#L45) · [`GainMap.flux_fourth`](./FourthGain.lean#L37) · [`Directions.coefficient_bound`](./SecondCoefficient.lean#L29) · [`full_budget`](./FullUpper.lean#L15) |
| [`eq:measure`][p2549] | Averaged block measure minus the joint measure | [`spectral`](./SpectralDifference.lean#L17) · [`Directions.omega`](./OmegaMeasure.lean#L23) · [`Directions.omega_integral`](./OmegaMeasure.lean#L26) |
| [`eq:k`][p2573] | Lower bound against the translated kernel | [`Directions.shift_integral`](./MeasuredMoments.lean#L75) · [`Directions.integrated_shifts`](./ShiftIntegration.lean#L35) · [`Directions.signed_shift_lower`](./ShiftIntegration.lean#L57) |
| [`eq:expmoment`][p2579] | The half-exponential moment of the total variation | [`Directions.omega_integrable`](./OmegaMeasure.lean#L32) · [`Directions.expmoment`](./OmegaMeasure.lean#L37) · [`Directions.signed_scale`](./SecondMomentBound.lean#L37) · [`Directions.second_moment_lower`](./SecondMomentBound.lean#L56) |

## S5. Frequency transport

| Source label | Statement or step | Lean |
| --- | --- | --- |
| [`sup:freq`][p2664] | From the probe integral to transport along a link | [`Maximizing.fourier_transport`](./FourierTransport.lean#L23) |
| [`eq:Pef`][p2674] | Polar connector conjugated by the two imaginary powers | [`propagator`](./ModularTransport.lean#L42) · [`transport_eq`](./LinkTailCost.lean#L41) |
| [`lem:transport`][p2680] | Lemma S5 after repair with uniform actions and frequencies | [`Repair.uniform_transport`](./RepairOptimal.lean#L79) · [`Paper.real_scales`](./UniformScales.lean#L20) |
| [`eq:trans`][p2683] | The two orientations of the weighted transport estimate | [`Maximizing.fourier_transport`](./FourierTransport.lean#L23) · [`Maximizing.fourier_uniform`](./FourierTransport.lean#L42) |
| [`eq:derivatives`][p2715] | Four differentiated blocks of the two-label probe and the remainder | [`derivative_formula`](./DerivativeTable.lean#L19) · [`derivative_error`](./DerivativeTable.lean#L35) |
| [`eq:smallcomm`][p2798] | Integrated commutator on a growing window | [`smallcomm`](./SmallCommutator.lean#L64) |
| [`eq:mult`][p2807] | The two Fourier multipliers and their lower bound | [`Harmonic.psi_transform`](./FourierMultipliers.lean#L19) · [`Harmonic.second_transform`](./FourierMultipliers.lean#L24) · [`Harmonic.multipliers_lower`](./FourierMultipliers.lean#L48) · [`Harmonic.second_derivative`](./FourierMultipliers.lean#L15) |
| [`eq:weightedV`][p2840] | The relative norm estimate on each link | [`relative_bound`](./LinkComparison.lean#L37) · [`sample_compare`](./LinkTailCost.lean#L20) · [`sample_compare_rev`](./LinkTailCost.lean#L26) |

## S6. The single cycle and diagonalization

| Source label | Statement or step | Lean |
| --- | --- | --- |
| [`sup:diag`][p2882] | Transport on a single cycle and simultaneous diagonalization | [`single`](./SingleCycle.lean#L59) · [`diagonal_gauge`](./DiagonalGauge.lean#L20) · [`LogPartition.diagonalize`](./DiagonalizePartition.lean#L32) |
| [`eq:pathest`][p2902] | Two relative norms along a path and transport of its action | [`FrequencyPath.pathest`](./PathNorms.lean#L36) · [`FrequencyPath.transport`](./PathTransport.lean#L41) · [`FrequencyPath.action`](./PathTransport.lean#L57) |
| [`eq:cycleB`][p2940] | The remaining compatibility equation on closing the cycle | [`Bridge.loop`](./TransportRules.lean#L30) · [`single_pair`](./SingleCycle.lean#L13) · [`single_hex`](./SingleCycle.lean#L27) |
| [`eq:single`][p2947] | Reduction to the endomorphism at one vertex | [`single`](./SingleCycle.lean#L59) · [`Compatible.representatives`](./ActionRepresentatives.lean#L32) |
| [`eq:loopcomm`][p2982] | Commutation after the two uses of the cycle | [`FrequencyPath.loopcomm`](./FrequencyLoops.lean#L19) |
| [`eq:commroot`][p3016] | Commutation with the positive root | [`FrequencyPath.trace_fast`](./LoopBounds.lean#L19) · [`FrequencyPath.commroot`](./LoopRoot.lean#L23) |
| [`eq:globalcomp`][p3057] | Comparison with the base Gram matrix along the cut chain | [`pair_card`](./CutCycle.lean#L17) · [`hex_card`](./CutCycle.lean#L27) · [`TreeFrame.globalcomp`](./GlobalComparison.lean#L36) |
| [`eq:globalcomm`][p3059] | The closing unitary and the relative flows | [`TreeFrame.globalcomm`](./GlobalComm.lean#L51) |
| [`eq:logbins`][p3064] | Truncated log gaps and the common translation of the bins | [`TreeFrame.logbins`](./LogBins.lean#L23) · [`TreeFrame.weighted_logbins`](./TraceCommutation.lean#L34) |
| [`eq:tracecomm`][p3077] | Trace-norm estimate for two roots | [`TreeFrame.tracecomm`](./TraceCommutation.lean#L22) |

## Additional statements in the text

| Source | Statement or calculation | Lean |
| --- | --- | --- |
| [L113][p113] | Introduction. The inequality from product minimizers | [`Smin_product_le`](./Inputs.lean#L72) |
| [L120][p120] | Introduction. The entangled pure witness and the lower bound on separable inputs | [`failure_iff_entangled`](./EntangledWitness.lean#L31) · [`minimum_on_separable`](./EntangledWitness.lean#L13) |
| [L226][p226] | Section 2. A local qubit or a fixed row and column in local bases | [`upperRank_of_local_dimension`](./EmbeddedClasses.lean#L12) · [`upperRank_of_cross`](./EmbeddedClasses.lean#L21) · [`UnitaryCross.upperRank_le_two`](./EmbeddedClasses.lean#L34) · [`previous_strong`](./ConsequencesOfRanks.lean#L29) |
| [L240][p240] | Section 2. Strict extension for every positive diagonal scaling of the alternating space | [`Qutrit.mem_scaledSpace`](./AlternatingSupports.lean#L26) · [`Qutrit.scaledSpace_state`](./StrictExtension.lean#L17) · [`Qutrit.strict_extension`](./StrictExtension.lean#L26) |
| [L242][p242] | Section 2. Full supports on both sides, joint rank three and constant Schmidt rank two | [`reduced_iff_full`](./ReducedSupports.lean#L37) · [`Qutrit.scaledSpace_reduced`](./AlternatingRanges.lean#L48) · [`Qutrit.scaledSpace_dim`](./AlternatingSupports.lean#L53) · [`Qutrit.scaledSpace_constant`](./AlternatingSupports.lean#L57) · [`Qutrit.scaledSpace_upper`](./AlternatingSupports.lean#L62) |
| [L286][p286] | Section 3. Positive Schmidt expansion before and after the two isometries | [`schmidt_expansion`](./SchmidtExpansion.lean#L52) · [`SchmidtExpansion.lift`](./SchmidtImages.lean#L16) · [`SchmidtExpansion.images`](./SchmidtImages.lean#L36) |
| [L301][p301] | Section 3. Spans of the active Schmidt families and their common dimension | [`SchmidtExpansion.left`](./SchmidtFrames.lean#L24) · [`SchmidtExpansion.right`](./SchmidtFrames.lean#L30) · [`SchmidtExpansion.card`](./SchmidtFrames.lean#L18) |
| [L317][p317] | Section 3. Each term of positive weight pulls back to a unit input | [`pullback_ket`](./Isometry.lean#L94) · [`minimum_le_lift_formation`](./PureDilation.lean#L15) · [`pure_lift_lower`](./PureDilation.lean#L40) |
| [L323][p323] | Section 3. Bound by the smaller of the two local dimensions | [`upperRank_le_min`](./ConsequencesOfRanks.lean#L15) · [`dimensions_of_high_rank`](./Choi.lean#L44) |
| [L351][p351] | Section 4. Operational cost equals regularized formation | [`Preparation.operational_limit`](./PreparationLimit.lean#L54) · [`Preparation.least_tail_rate`](./PreparationLimit.lean#L46) · [`Preparation.Achievable.lower`](./RateConverse.lean#L34) · [`Preparation.direct_at_limit`](./PreparationLimit.lean#L33) |
| [L356][p356] | Section 4. Cost in ebits using tensor powers of singlets and Bures accuracy | [`Preparation.singlets_state`](./SingletCopies.lean#L45) · [`Preparation.singlet_least`](./SingletCost.lean#L51) · [`Preparation.singlet_nats`](./SingletCost.lean#L63) · [`Paper.singletNats`](./PaperStatements.lean#L92) |
| [L400][p400] | Section 4. Iteration on correlated copies | [`peel_many`](./Peeling.lean#L72) · [`blockEF_correlated`](./Peeling.lean#L89) · [`EC_correlated`](./EntanglementCost.lean#L97) |
| [L437][p437] | Section 4. Ensemble transport on the positive labels of any finite law | [`Paper.sum_active`](./PositiveEnsembles.lean#L11) · [`Paper.positive_mix`](./PositiveEnsembles.lean#L27) · [`Paper.positive_mean`](./PositiveEnsembles.lean#L23) · [`Paper.lift_ket_injective`](./PositiveEnsembles.lean#L33) · [`Paper.ensemble_bijection`](./PositiveEnsembles.lean#L41) |
| [L476][p476] | Section 4. Finite-length identity before the HSW limit | [`StrongChannel.blockChi_add_tail`](./Capacity.lean#L49) · [`eligible_block_chi`](./MainResults.lean#L139) |
| [L483][p483] | Section 4. Earlier sufficient conditions for the communication equalities | [`previous_output_bound`](./ConsequencesOfRanks.lean#L21) · [`previous_communication`](./ConsequencesOfRanks.lean#L39) |
| [L532][p532] | Section 5. Purification and the channel inequality for a qubit input | [`retained_input`](./InputBlocks.lean#L77) · [`qubit_input_reference`](./ChannelInterpretation.lean#L55) · [`qubit_reference_minimum`](./ChannelInterpretation.lean#L76) |
| [L543][p543] | Section 5. Product input and equality for a pure marginal | [`rank_one_input_product`](./ChannelInterpretation.lean#L14) · [`rank_one_input_exact`](./ChannelInterpretation.lean#L42) |
| [L633][p633] | Section 6. First qutrit support | [`Qutrit.example_ranks`](./NumericalPairs.lean#L24) · [`Qutrit.first_pair`](./QutritIndependence.lean#L79) · [`Qutrit.first_local`](./QutritIndependence.lean#L29) · [`Qutrit.first_invertible`](./QutritSpaces.lean#L60) |
| [L642][p642] | Section 6. Second qutrit support and exclusion of a row and a column | [`Qutrit.channel_maxima`](./NumericalPairs.lean#L29) · [`Qutrit.second_scaledSpace`](./NumericalPairs.lean#L19) · [`Qutrit.second_space`](./QutritSpaces.lean#L34) · [`Qutrit.constant_rank`](./QutritSpaces.lean#L47) · [`Qutrit.second_local`](./QutritIndependence.lean#L63) · [`Qutrit.second_no_cross`](./QutritIndependence.lean#L94) |
| [L678][p678] | Section 6. Both Choi tests in the first example | [`Qutrit.triangular_schur`](./FirstNPT.lean#L77) · [`Qutrit.schur_diagonals`](./FirstNPT.lean#L36) · [`Qutrit.first_npt`](./FirstNPT.lean#L115) · [`Qutrit.first_not_breaking`](./FirstNPT.lean#L132) |
| [L687][p687] | Section 6. Both Choi tests in the second example | [`Qutrit.second_minor`](./SecondNPT.lean#L30) · [`Qutrit.second_complement_minor`](./SecondNPT.lean#L38) · [`Qutrit.second_npt`](./SecondNPT.lean#L47) · [`Qutrit.second_not_breaking`](./SecondNPT.lean#L66) |
| [L701][p701] | Section 6. Equal entanglement before filtering and two distinct entropies after filtering | [`Qutrit.unfiltered_entropy`](./UnfilteredEntropy.lean#L53) · [`Qutrit.filtered_entropy`](./FilteredEntropy.lean#L16) · [`Qutrit.filtered_strict`](./FilteredEntropy.lean#L27) |
| [L714][p714] | Section 6. Exact full trace norms and the failure of the noise condition | [`Qutrit.first_environment_spectrum`](./QutritNoise.lean#L25) · [`Qutrit.first_distance`](./QutritNoise.lean#L39) · [`Qutrit.second_distance`](./QutritNoise.lean#L56) · [`Qutrit.noise_exclusion`](./EnvironmentDiameter.lean#L39) |
| [L737][p737] | Section 6. Necessary conditions in dimension three | [`qutrit_witness`](./WitnessResults.lean#L64) · [`qutrit_invertible`](./WitnessResults.lean#L85) · [`Qutrit.second_singular`](./QutritSpaces.lean#L52) |
| [L1093][p1093] | S1. Support coordinates in a prescribed orthonormal frame, including the off-diagonal entries | [`isometryOfFrame`](./Blocks.lean#L38) · [`expand_in`](./Expansion.lean#L58) · [`block_gram`](./Blocks.lean#L47) · [`blockCost_trace`](./Blocks.lean#L85) · [`rank_two_in_frame`](./FrameRetention.lean#L23) |
| [L1148][p1148] | S1. Entropy of the combined coefficient matrix and the measured average | [`combined_matrix_entropy`](./FrameRetention.lean#L13) · [`measured_matrix_entropy`](./SixMatrix.lean#L45) · [`branch_ensemble`](./Branches.lean#L93) · [`EF_le_retained`](./Branches.lean#L108) · [`Paper.ensemble_bijection`](./PositiveEnsembles.lean#L41) |
| [L1153][p1153] | S1. The KL term accounts for the whole bound while both individual roofs vanish | [`two_label_matrices`](./RelativeEntropyExample.lean#L72) · [`copied_marginals`](./ExampleEnsembles.lean#L24) · [`copied_example`](./RelativeEntropyExample.lean#L58) · [`log_two_gain`](./RelativeEntropyExample.lean#L82) |
| [L1210][p1210] | S1. A second ensemble, the symmetric projection and the separability of the second marginal | [`RankThree.projection_identity`](./ThreeContraction.lean#L42) · [`RankThree.product_decomposition`](./PauliEnsemble.lean#L50) · [`RankThree.separable_DF`](./ExampleEnsembles.lean#L36) · [`RankThree.formation_DF`](./PauliEnsemble.lean#L54) |
| [L1219][p1219] | S1. Strong superadditivity and minimum output entropy for the same example | [`RankThree.strong_bound`](./RankThreeExample.lean#L16) · [`RankThree.first_minimum`](./RankThreeChannels.lean#L12) · [`RankThree.second_minimum`](./RankThreeChannels.lean#L28) · [`RankThree.product_minimum`](./RankThreeChannels.lean#L34) |
| [L1224][p1224] | S2. Restriction to the local supports and the small-dimension case | [`restrict_local`](./RestrictLocal.lean#L38) · [`full_local_cases`](./ClassifiedReduction.lean#L10) · [`small_of_compression`](./SmallReduction.lean#L70) · [`two_row_compression`](./TwoRow.lean#L13) |
| [L1250][p1250] | S2. Spanning ranges and vanishing common kernel | [`reduced_of_full`](./ReducedSpace.lean#L20) · [`ranges_transpose_iff`](./ReducedKernel.lean#L11) · [`reduced_iff_kernel`](./ReducedKernel.lean#L54) |
| [L1252][p1252] | S2. Exclusion of upper rank one | [`RankSpace.upper_one_dichotomy`](./CommonLine.lean#L17) · [`RankSpace.CommonLine.dimension`](./ReducedRanks.lean#L14) · [`Reduced.upper_two`](./ReducedRanks.lean#L32) |
| [L1259][p1259] | S2. Hyperplane, line and choice of unitary bases | [`cross_hyperplane`](./CrossHyperplane.lean#L37) · [`row_codimension`](./CrossHyperplane.lean#L24) · [`ket_axis`](./UnitaryCross.lean#L12) · [`unitary_cross`](./UnitaryCross.lean#L35) |
| [L1264][p1264] | S2. The full alternating space up to two invertible changes of coordinates | [`RankSpace.classify`](./Classification.lean#L44) · [`classify_support`](./Classification.lean#L59) · [`reduced_rank_cases`](./EquivalentAlternating.lean#L69) · [`equivalent_alternating`](./EquivalentAlternating.lean#L40) |
| [L1268][p1268] | S2. Congruence of alternating matrices and the positive diagonal scaling | [`skew_congruence`](./SkewCongruence.lean#L18) · [`common_factor`](./CommonFactor.lean#L28) · [`alternating_bases`](./SkewBases.lean#L27) · [`EquivalentAlternating.unitary`](./ExactClassification.lean#L53) |
| [L1285][p1285] | S2. Correlated states supported on one row and one column | [`corner_two_rows`](./CornerRows.lean#L21) · [`mixed_star`](./MixedStar.lean#L26) |
| [L1288][p1288] | S2. Rank-one reset channels, the converse isometry and additivity at order one | [`Reset.InCross.channel`](./ResetMap.lean#L41) · [`Reset.dilation`](./ResetDilation.lean#L49) · [`Reset.representation`](./ResetDilation.lean#L53) · [`Reset.characterization`](./ResetChannels.lean#L27) · [`Reset.minimum`](./ResetChannels.lean#L55) |
| [L1311][p1311] | S2. Separate row and column dimensions, rectangular padding and the full matrix | [`Paper.paddedMass`](./BlockPadding.lean#L16) · [`Paper.paddedNorm`](./BlockPadding.lean#L20) · [`Paper.paddedEntropy`](./BlockPadding.lean#L24) · [`Paper.tag_apply`](./BlockPadding.lean#L46) · [`Paper.includePart_apply`](./BlockPadding.lean#L54) · [`Paper.part_eq`](./BlockPadding.lean#L57) · [`Paper.six_blocks_dependent`](./BlockPadding.lean#L71) |
| [L1320][p1320] | S2. Why all-positive signs fail and what changing a whole row preserves | [`SignExample.difference`](./SignSpectrum.lean#L50) · [`SignExample.equality`](./SignExample.lean#L47) · [`SignExample.all_positive_fails`](./SignExample.lean#L52) · [`six_blocks_row_phase`](./MatrixInvariance.lean#L35) |
| [L1728][p1728] | S3. Sum of the coefficient ranks and the singular-value floor | [`frame_dimension`](./FrameSizes.lean#L36) · [`uniform_weights`](./FrameSizes.lean#L40) |
| [L1758][p1758] | S3. The positive definite increment and its extension to singular inputs | [`g_increment_pd`](./EntropyOrder.lean#L55) · [`g_increment`](./EntropyOrder.lean#L72) · [`mixGain_mono`](./EntropyOrder.lean#L83) |
| [L1782][p1782] | S3. Original probe weights and the factor of four in the gain | [`row_weights`](./ProbeWeights.lean#L27) · [`col_weights`](./ProbeWeights.lean#L34) · [`unscaled_eq`](./ProbeWeights.lean#L19) |
| [L1809][p1809] | S3. Logarithmic decay from the two trace masses and the integrable majorant | [`Paper.weighted_log_le`](./PaperEntropy.lean#L10) · [`Paper.mass_tail`](./PaperEntropy.lean#L18) · [`Paper.tail_from_mix`](./PaperEntropy.lean#L32) · [`mix_nonneg`](./PenaltyPairs.lean#L24) · [`mix_bound`](./PenaltyPairs.lean#L28) |
| [L1811][p1811] | S3. Pinching and the entropy cost on the two probe labels | [`pinch_blocks`](./ProbePinching.lean#L47) · [`pinch_entropy`](./ProbePinching.lean#L53) · [`pinched_gain`](./ProbeDiagonal.lean#L63) |
| [L1829][p1829] | S3. Two decompositions of the common state for positive trace distance | [`Paper.common_state`](./PaperContinuity.lean#L54) |
| [L1836][p1836] | S3. Joint and marginal binary mixing bounds and their difference | [`Paper.hbin_phi`](./PaperContinuity.lean#L16) · [`Paper.binary_gap`](./PaperContinuity.lean#L23) · [`Paper.binary_conditional`](./PaperContinuity.lean#L38) |
| [L1843][p1843] | S3. Natural logarithms, two binary entropy terms and the zero-distance case | [`Paper.continuityBound`](./PaperContinuity.lean#L72) · [`Paper.conditional_continuity`](./PaperContinuity.lean#L96) · [`Paper.continuity_formula`](./PaperContinuity.lean#L75) · [`Paper.continuity_mono`](./PaperContinuity.lean#L82) · [`conditional_change`](./FlagUniform.lean#L32) |
| [L1849][p1849] | S3. Iterated mixing, probability entropy and the untouched marginal | [`Paper.mix_sum`](./MixingBounds.lean#L69) · [`Paper.entropy_mixture`](./MixingBounds.lean#L83) · [`Paper.gram_total`](./PaperEntropy.lean#L45) |
| [L1854][p1854] | S3. Bound by log m + log d + the operator norm of the cost | [`Paper.combined_gap`](./PaperEntropy.lean#L53) · [`Paper.operator_cost`](./MixingBounds.lean#L99) · [`Paper.objective_from_mix`](./PaperEntropy.lean#L63) · [`Paper.unregulated_bound`](./MixingBounds.lean#L113) |
| [L2229][p2229] | S4. Two contractions and a direct sum for the gradient estimate | [`Imaginary.factorization`](./CoefficientFactors.lean#L37) · [`Imaginary.left_contraction`](./CoefficientFactors.lean#L26) · [`Imaginary.right_contraction`](./CoefficientFactors.lean#L31) |
| [L2252][p2252] | S4. Dilation, scalar Lipschitz constant and the singular-value estimate | [`Imaginary.scalar_lipschitz`](./DilationScalar.lean#L47) · [`Imaginary.hermitian_lipschitz`](./HermitianLipschitz.lean#L40) · [`Imaginary.singular_lipschitz`](./SingularLipschitz.lean#L30) · [`Imaginary.path_lipschitz`](./PhaseStability.lean#L47) |
| [L2297][p2297] | S4. Exact eigenvalues of the triangular factor's Gram matrix | [`signFactor`](./SignFactor.lean#L15) · [`sign_factor`](./SignFactor.lean#L22) · [`sign_diagonal`](./SignGramSpectrum.lean#L23) · [`sign_eigenvalues`](./SignGramSpectrum.lean#L29) · [`sign_spectral_floor`](./SignGramSpectrum.lean#L43) |
| [L2305][p2305] | S4. Binary mixture and the entropy loss from averaging the two signs | [`signed_mixture`](./SignGram.lean#L38) · [`sign_loss`](./SignLoss.lean#L24) · [`sign_entropy`](./FineMix.lean#L47) · [`sign_binary`](./LogarithmicError.lean#L106) |
| [L2307][p2307] | S4. Sign error with the actual binary entropy before a power bound | [`IntegralProbe.binaryLoss_nonneg`](./LogarithmicError.lean#L15) · [`ordered_binary`](./LogarithmicError.lean#L124) · [`ordered_sum_binary`](./LogarithmicError.lean#L157) · [`sign_total_binary`](./LogarithmicError.lean#L168) |
| [L2325][p2325] | S4. Discarded ordered integral with the logarithmic factor retained | [`log_scale_gap`](./LogarithmicError.lean#L21) · [`log_tail_point`](./LogarithmicError.lean#L40) · [`pair_tail_log`](./LogarithmicError.lean#L50) · [`side_tail_log`](./LogarithmicError.lean#L83) · [`penalty_tail_log`](./LogarithmicError.lean#L93) |
| [L2327][p2327] | S4. Uniform error in the smoothed objective and differentiation of its integral | [`smooth_change`](./SignScore.lean#L53) · [`average_taylor`](./AverageDerivative.lean#L33) · [`smooth_derivative`](./SmoothFirstVariation.lean#L28) · [`smooth_split_error`](./LogarithmicError.lean#L194) · [`smooth_seven_eighths`](./LogarithmicError.lean#L213) |
| [L2328][p2328] | S4. From the separated errors to the exponent 7/8 | [`smooth_split_error`](./LogarithmicError.lean#L194) · [`smooth_seven_eighths`](./LogarithmicError.lean#L213) |
| [L2333][p2333] | S4. Lipschitz bound for the smoothed functional and uniform continuity on fixed balls | [`smooth_lip`](./SmoothModulus.lean#L61) · [`objective_modulus`](./SignedModulus.lean#L34) · [`uniform_objective`](./UniformObjective.lean#L24) |
| [L2348][p2348] | S4. Finite-dimensional bounds for the repaired objective gap | [`gap_after_repair`](./RepairGap.lean#L21) · [`smooth_truncations`](./SmoothTruncations.lean#L29) |
| [L2382][p2382] | S4. The two probe slots and the passage from one square Gram bound to both orientations | [`reverse_square`](./CoefficientGaps.lean#L43) · [`sum_floor`](./CoefficientGaps.lean#L53) · [`sum_gaps`](./CoefficientGaps.lean#L62) · [`IntegralProbe.BothGaps.flip`](./CoefficientGaps.lean#L22) |
| [L2388][p2388] | S4. Inverse bounds on the compact coefficient ranges | [`inverse_bounds`](./SVDFlag.lean#L27) · [`three_inverses`](./LabelInverses.lean#L30) · [`coefficient_floors`](./CoefficientFloors.lean#L35) · [`sign_units`](./LabelInverses.lean#L59) · [`CoefficientFrame.flag_gaps`](./FlagCoefficientGaps.lean#L79) |
| [L2389][p2389] | S4. Frame decoder and each compact singular block on the active subspace | [`CoefficientFrame.support_floor`](./FlagCoefficientGaps.lean#L14) · [`CoefficientFrame.piece_gram`](./FlagCoefficientGaps.lean#L37) |
| [L2391][p2391] | S4. Lower bounds from the compact flag frames, the probe amplitudes and the signed pair | [`CoefficientFrame.frame_gap`](./FlagCoefficientGaps.lean#L51) · [`CoefficientFrame.flag_floor`](./FlagCoefficientGaps.lean#L102) · [`slot_floor`](./CoefficientGaps.lean#L71) · [`probe_gaps`](./CoefficientGaps.lean#L105) · [`sign_gaps`](./CoefficientGaps.lean#L123) |
| [L2393][p2393] | S4. Repeated row and column matrices on the used coefficient ranges | [`reference_lift`](./EdgeReference.lean#L25) · [`RelativeLog.restricted`](./ReferenceGrams.lean#L19) · [`RelativeLog.range_commute`](./ReferenceGrams.lean#L53) · [`RelativeLog.reference_bounds`](./ReferenceGrams.lean#L69) |
| [L2398][p2398] | S4. Passing through the commuting label matrix | [`RelativeLog.coefficient_ceiling`](./ReferenceGrams.lean#L34) · [`RelativeLog.commute_order`](./ReferenceGrams.lean#L47) |
| [L2401][p2401] | S4. Edge comparison with the exact factor 1/(1+M²) | [`RelativeLog.edge_compare`](./ReferenceGrams.lean#L23) · [`RelativeLog.edge_log_exact`](./SupportSandwich.lean#L73) |
| [L2404][p2404] | S4. Common coefficients for the five maps, with a separate result for fixed general coefficients | [`pairGap_bounds`](./CoefficientGaps.lean#L99) · [`IntegralProbe.BothGaps.weaken`](./CoefficientGaps.lean#L27) · [`fixed_gaps`](./CoefficientGaps.lean#L33) · [`RelativeLog.reduce_control`](./PaperComparison.lean#L16) · [`RegularComponent.estimates`](./ComponentEstimates.lean#L16) |
| [L2405][p2405] | S4. Positivity and scale dependence of the constants | [`RelativeLog.base_pos`](./PaperFactors.lean#L17) · [`RelativeLog.upper_one`](./SupportSandwich.lean#L20) · [`RelativeLog.constant_pos`](./PaperFactors.lean#L20) · [`RelativeLog.gap_small`](./PaperFactors.lean#L33) |
| [L2406][p2406] | S4. Both Gram sandwiches with lower factor $b_1 M^{-2}\ell^3 e^{-\lvert c\rvert}$ | [`RelativeLog.sandwich`](./SupportSandwich.lean#L30) · [`RelativeLog.lower_eq`](./PaperFactors.lean#L25) · [`RelativeLog.both_sides`](./PaperComparison.lean#L69) · [`IntegralProbe.AllEstimates`](./ComponentEstimates.lean#L44) |
| [L2409][p2409] | S4. Constants uniform over dimensions, parameters and all five components | [`IntegralProbe.all_cutoffs`](./ComponentEstimates.lean#L28) · [`IntegralProbe.component_with_gaps`](./ComponentEstimates.lean#L57) · [`IntegralProbe.component_estimates`](./ComponentEstimates.lean#L111) · [`IntegralProbe.general_estimates`](./ComponentEstimates.lean#L114) |
| [L2412][p2412] | S4. Insert the reference logarithm, pass to the adjoint and restore probe scale | [`RelativeLog.support_log`](./SupportSandwich.lean#L99) · [`RelativeLog.edge_tuple`](./RangeLog.lean#L18) · [`RelativeLog.left_adj`](./RangeLog.lean#L45) · [`RelativeLog.factor_bound`](./PaperFactors.lean#L41) · [`RelativeLog.one_side`](./PaperComparison.lean#L42) |
| [L2415][p2415] | S4. Operator norm bounds after completing the common null space | [`RelativeLog.op_compare`](./SupportSandwich.lean#L56) · [`RelativeLog.supported_norm`](./SupportSandwich.lean#L85) · [`RelativeLog.edge_log_exact`](./SupportSandwich.lean#L73) |
| [L2418][p2418] | S4. Integration over the active class with a uniform coefficient-weighted estimate for small gaps | [`RelativeLog.uniform_row`](./RangeLog.lean#L88) · [`RelativeLog.uniform_col`](./RangeLog.lean#L101) · [`RelativeLog.weighted_log`](./WeightedLog.lean#L17) · [`RelativeLog.row_log`](./SharedLog.lean#L34) · [`RelativeLog.col_log`](./SharedColumn.lean#L15) |
| [L2437][p2437] | S4. Integrated logarithm bound and the exponent 1−α | [`IntegralProbe.probe_complexity`](./LogarithmicMoment.lean#L48) · [`IntegralProbe.integrated_size`](./LogarithmicMoment.lean#L77) · [`IntegralProbe.station_size`](./LogarithmicMoment.lean#L102) |
| [L2440][p2440] | S4. First absolute moment on the real line and on the product parameter space | [`IntegralProbe.laplace_first`](./LogarithmicMoment.lean#L11) · [`IntegralProbe.probe_first`](./LogarithmicMoment.lean#L31) |
| [L2555][p2555] | S4. Total mass, first moment and second moment of the signed measure | [`Directions.mass_zero`](./MeasuredMoments.lean#L51) · [`Directions.first_integral`](./MeasuredMoments.lean#L59) · [`Directions.second_integral`](./MeasuredMoments.lean#L65) |
| [L2600][p2600] | S4. Cancellation of the middle factors and the half-moment bound | [`flagged_cancellation`](./SVDFlag.lean#L52) · [`probe_cancellation`](./LabelCancellation.lean#L40) · [`signed_cancellation`](./LabelCancellation.lean#L65) · [`Directions.joint_half`](./SpectralSides.lean#L67) |
| [L2618][p2618] | S4. Integral of the kernel tail and the quadratic expansion | [`kernel_integral`](./KernelIntegral.lean#L22) · [`kernel_integral_half`](./HalfKernel.lean#L65) · [`quadratic_integral`](./SignedPolynomial.lean#L40) |
| [L2640][p2640] | S4. The signed moments give the bound on the mean squared residual | [`Directions.second_moment_lower`](./SecondMomentBound.lean#L56) · [`SmoothProblem.omega_lower`](./AveragedSquare.lean#L57) · [`SmoothProblem.residual_small`](./AveragedSquare.lean#L72) |
| [L2686][p2686] | S5. A common accuracy threshold for the probe and transport estimates in every finite dimension | [`Stage.Bounds`](./ProbeStage.lean#L38) · [`Stage.Conclusions`](./ProbeStage.lean#L64) · [`finite_estimates`](./StageBounds.lean#L23) · [`uniform_estimates`](./StageBounds.lean#L34) · [`Paper.real_scales`](./UniformScales.lean#L20) |
| [L3067][p3067] | S6. Integrated oscillation, strict positivity and both endpoint limits | [`integral_oscillation`](./Oscillation.lean#L25) · [`oscillation_integral_pos`](./OscillationEndpoints.lean#L11) · [`oscillation_at_zero`](./OscillationEndpoints.lean#L26) · [`oscillation_at_infinity`](./OscillationEndpoints.lean#L41) · [`truncated_gap`](./TruncatedGap.lean#L46) |
| [L3070][p3070] | S6. Hyperbolic tangent and the commutator factorization | [`rootRatio_tanh`](./RootRatio.lean#L15) · [`tanh_control`](./RootRatio.lean#L30) · [`factor_gap`](./RelativeGap.lean#L20) · [`gap_hs`](./RelativeGap.lean#L32) · [`gap_trace`](./RelativeGap.lean#L39) |
| [L3093][p3093] | S6. Exact splitting probability and the common shift | [`grid_probability`](./GridSplit.lean#L64) · [`grid_expectation`](./GridCut.lean#L47) · [`choose_translation`](./GridMean.lean#L21) · [`TreeFrame.translation`](./RootTranslation.lean#L60) |
| [L3111][p3111] | S6. The two weights for the closing unitary | [`weighted_log_gap`](./LogRatioIdentities.lean#L11) · [`logEnergy_pair`](./LogRatioIdentities.lean#L20) · [`TreeFrame.weighted_logbins`](./TraceCommutation.lean#L34) |
| [L3136][p3136] | S6. Trace on the compressed blocks and interpolation | [`weightedTrace`](./WeightedTrace.lean#L13) · [`weighted_cyclic`](./WeightedTrace.lean#L18) · [`weighted_interpolation`](./WeightedTrace.lean#L59) |
| [L3151][p3151] | S6. The three commutators in the weighted norms | [`LogPartition.ZZ_one`](./PartitionCommutators.lean#L22) · [`LogPartition.ZV`](./LogPartition.lean#L63) · [`LogPartition.normal_one`](./PartitionCommutators.lean#L33) |
| [L3180][p3180] | S6. Refinement inside each block and rounding | [`CentralFamily.refine_grid`](./RefineGrid.lean#L30) · [`midpoint_error`](./MidpointGrid.lean#L18) · [`CentralFamily.successive`](./Successive.lean#L31) · [`CentralFamily.common_basis`](./CommonBasis.lean#L37) |
| [L3218][p3218] | S6. Recombination on tree edges and the closing edge | [`LogPartition.diagonalize`](./DiagonalizePartition.lean#L32) · [`TreeFrame.diagonal_edges`](./DiagonalEdges.lean#L21) · [`diagonal_gauge`](./DiagonalGauge.lean#L20) |
| [L3236][p3236] | S6. Mass and objective converge through repair and the final approximation | [`Repair.limits`](./RepairLimits.lean#L19) · [`Repair.changed`](./RepairLimits.lean#L33) · [`mass_convergence`](./ObjectiveLimit.lean#L21) · [`objective_convergence`](./ObjectiveLimit.lean#L39) |
| [L3242][p3242] | S6. Scalar bound by direct sums and homogeneity | [`direct_objective`](./ObjectiveDirect.lean#L19) · [`direct_upper`](./ObjectiveDirect.lean#L42) · [`Repair.le_scalar`](./ContinuousScalar.lean#L19) · [`best_eq_fixed`](./ContinuousScalar.lean#L32) |
| [L3260][p3260] | S6. Removal of the two regularizations and padding | [`remove_regulation`](./RemoveRegulation.lean#L20) · [`rectangular`](./RemoveRegulation.lean#L43) · [`two_block`](./CycleClosure.lean#L11) · [`six_block`](./CycleClosure.lean#L18) |

The open problem for two qutrit-to-qutrit channels remains open here. The dimension-three results above are necessary conditions for a violation.

[p437]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L437
[p1311]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1311
[p1758]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1758
[p1782]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1782
[p1809]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1809
[p1811]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1811
[p1829]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1829
[p1836]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1836
[p1843]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1843
[p1849]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1849
[p1854]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1854
[p2307]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2307
[p2325]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2325
[p2328]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2328
[p2382]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2382
[p2389]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2389
[p2391]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2391
[p2393]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2393
[p2398]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2398
[p2401]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2401
[p2404]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2404
[p2405]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2405
[p2406]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2406
[p2409]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2409
[p2412]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2412
[p2415]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2415
[p2418]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2418
[p2437]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2437
[p2440]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2440
[p103]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L103
[p106]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L106
[p122]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L122
[p177]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L177
[p183]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L183
[p196]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L196
[p209]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L209
[p217]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L217
[p259]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L259
[p273]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L273
[p275]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L275
[p279]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L279
[p327]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L327
[p340]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L340
[p342]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L342
[p361]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L361
[p372]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L372
[p374]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L374
[p441]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L441
[p449]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L449
[p451]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L451
[p457]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L457
[p459]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L459
[p499]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L499
[p515]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L515
[p520]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L520
[p614]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L614
[p617]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L617
[p1000]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1000
[p1016]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1016
[p1059]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1059
[p1070]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1070
[p1075]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1075
[p1116]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1116
[p1142]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1142
[p1164]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1164
[p1222]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1222
[p1237]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1237
[p1240]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1240
[p1310]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1310
[p1315]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1315
[p1350]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1350
[p1378]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1378
[p1391]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1391
[p1445]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1445
[p1470]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1470
[p1509]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1509
[p1516]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1516
[p1521]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1521
[p1568]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1568
[p1586]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1586
[p1613]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1613
[p1646]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1646
[p1698]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1698
[p1721]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1721
[p1755]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1755
[p1761]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1761
[p1778]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1778
[p1780]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1780
[p1790]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1790
[p1797]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1797
[p1868]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1868
[p1939]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1939
[p1956]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1956
[p1971]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1971
[p1990]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1990
[p2033]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2033
[p2078]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2078
[p2113]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2113
[p2132]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2132
[p2138]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2138
[p2158]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2158
[p2166]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2166
[p2177]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2177
[p2188]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2188
[p2201]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2201
[p2205]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2205
[p2219]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2219
[p2311]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2311
[p2341]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2341
[p2352]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2352
[p2367]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2367
[p2372]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2372
[p2413]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2413
[p2442]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2442
[p2448]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2448
[p2459]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2459
[p2483]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2483
[p2497]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2497
[p2526]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2526
[p2549]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2549
[p2573]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2573
[p2579]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2579
[p2664]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2664
[p2674]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2674
[p2680]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2680
[p2683]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2683
[p2715]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2715
[p2798]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2798
[p2807]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2807
[p2840]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2840
[p2882]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2882
[p2902]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2902
[p2940]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2940
[p2947]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2947
[p2982]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2982
[p3016]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L3016
[p3057]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L3057
[p3059]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L3059
[p3064]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L3064
[p3077]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L3077
[p113]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L113
[p120]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L120
[p226]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L226
[p240]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L240
[p242]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L242
[p286]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L286
[p301]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L301
[p317]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L317
[p323]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L323
[p351]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L351
[p356]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L356
[p400]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L400
[p476]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L476
[p483]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L483
[p532]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L532
[p543]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L543
[p633]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L633
[p642]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L642
[p678]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L678
[p687]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L687
[p701]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L701
[p714]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L714
[p737]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L737
[p1093]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1093
[p1148]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1148
[p1153]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1153
[p1210]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1210
[p1219]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1219
[p1224]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1224
[p1250]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1250
[p1252]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1252
[p1259]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1259
[p1264]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1264
[p1268]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1268
[p1285]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1285
[p1288]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1288
[p1320]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1320
[p1728]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L1728
[p2229]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2229
[p2252]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2252
[p2297]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2297
[p2305]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2305
[p2327]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2327
[p2333]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2333
[p2348]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2348
[p2388]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2388
[p2555]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2555
[p2600]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2600
[p2618]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2618
[p2640]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2640
[p2686]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L2686
[p3067]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L3067
[p3070]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L3070
[p3093]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L3093
[p3111]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L3111
[p3136]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L3136
[p3151]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L3151
[p3180]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L3180
[p3218]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L3218
[p3236]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L3236
[p3242]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L3242
[p3260]: https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L3260
