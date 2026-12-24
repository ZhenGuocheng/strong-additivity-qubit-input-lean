# Finite approximations

[Proof guide](./README.md) · [Continuous argument](./README.md#s3-maximizers-and-repair) · [Paper index](./PaperIndex.md)

This supplement records estimates for finite combinations of maps and finite approximations of the Gram penalty. The proofs of [`two_block`](./CycleClosure.lean#L11) and [`six_block`](./CycleClosure.lean#L18) use [`IntegralProbe.rectangular`](./RemoveRegulation.lean#L43) with the continuous regularization. The estimates here also describe the shared linear algebra of the two-copy variation and the cycle.

## Uniform estimates for the variations

For orthogonal coefficients with squared norms $q_i$ the functional [`blockGain`](./BlockVariation.lean#L16) is $G(\sum_i K_i \otimes Y_i)-\sum_i q_i G(Y_i)$. [`deriv_blockGain`](./BlockVariation.lean#L38) applies at all ranks. [`defect_holder`](./HolderDefect.lean#L43) controls the change of its gradient and [`blockGain_taylor`](./BlockTaylor.lean#L20) gives an explicit first-order remainder of order $t^{3/2}$ for $0\leq t\leq 1$. On a fixed ball the constants depend only on the number of coefficients and the number of coefficient rows, uniformly for $q_i\leq1$.

The proof centers every logarithm at a common reference. [`gamma_shift`](./LogShift.lean#L39) bounds the squared Hilbert–Schmidt norm of $(\log H-\log XX^*)X$ by $\operatorname{Tr}(H-XX^*)$ for $H\geq XX^*$ positive definite, using zero on the kernel. [`gamma_relative`](./RelativeGradient.lean#L25) controls changes in the centered gradient. [`common_reference`](./CommonReference.lean#L32) gives a reference with trace bounded independently of the auxiliary dimensions.

[`avg_log_diff`](./LogPairing.lean#L31) and [`avg_sandwich`](./HessianOrder.lean#L18) represent the logarithm difference and the entropy Hessian by integrals on the unit interval. [`logForm_antitone`](./HessianOrder.lean#L50) and [`logForm_gap`](./HessianGap.lean#L32) control the change of curvature under positive perturbations. [`trace_taylor`](./TraceTaylor.lean#L40) gives two-sided remainder bounds from relative matrix inequalities.

## From logarithm bounds on spectral bands to trace tails

For positive definite $X$ and positive semidefinite $E$, [`BandControl`](./BandPressure.lean#L18) bounds the compression of $\log(X+p^k E)-\log X$ to each band $[\ell,\ell/p]$ by $Cq^k I$. With a fixed positive lower bound for $X$, [`choose_band_cutoff`](./FiniteBands.lean#L63) and [`band_of_finite`](./FiniteBands.lean#L36) reduce this condition to finitely many tests on a common upper bound. The constrained maxima below satisfy these tests.

[`middle_compressed_le`](./BandResolvent.lean#L47) converts a logarithm bound into an estimate for a parallel sum. [`BandControl.above`](./BandPressure.lean#L59) and [`BandControl.below`](./BandPressure.lean#L85) give distinct geometric rates on opposite sides of the resolvent shift. [`sum_compressions`](./BandSum.lean#L19) combines the bounds even when bands overlap, yielding [`BandControl.green`](./BandTail.lean#L24).

[`green_direction`](./PencilGap.lean#L56) tests the resolvent difference on positive eigendirections of the pencil. The recurrence [`excess_step`](./TraceTail.lean#L31) then gives [`rapid_of_band`](./BandTail.lean#L62). For every $r>0$ there is a dimension-independent $B$ such that $\operatorname{Tr}(p^n E-X)_+\le B r^n\operatorname{Tr}E$ for every $n$ under the band hypothesis.

## Finite penalties and phase variations

[`linkPenalty`](./LinkPenalty.lean#L14) uses both orders of a pair of Gram matrices and a finite sum of scales $p^k$ with weights $q^{-k}$. [`g_increment`](./EntropyOrder.lean#L72) and [`g_convex`](./EntropyOrder.lean#L45) apply on the closed positive cone. They yield nonnegativity, monotonicity in the cutoff and [`linkPenalty_le`](./MixBounds.lean#L59), a uniform upper bound for $\sqrt p<q<1$.

[`LowerCurve`](./LowerCurve.lean#L13) records a lower bound on the symmetric second difference. [`quadratic_g`](./QuadraticEntropy.lean#L45) computes the second variation along a positive definite quadratic pencil. Combining [`mixGain_variation`](./MixVariation.lean#L41) over the scales gives [`linkPenalty_variation`](./LinkPenalty.lean#L75).

For $Y\mapsto Y(I+itP)$ with $P=P^*$, [`phase_left`](./PhaseGram.lean#L32) and [`phase_preserves`](./PhaseGram.lean#L72) preserve a fixed positive lower bound on both Gram matrices. [`phase_base`](./PhaseBase.lean#L47) bounds the loss from the full matrix and the varied block under the stated lower bound on the full Gram matrix. The argument allows the latter to have a kernel.

[`PhaseBound`](./PhaseBand.lean#L15) expresses the second variation inequality for the gradient on one link. [`quadratic_loss`](./BandQuadratic.lean#L64) controls the commutator term on a band. [`PhaseBound.band`](./PhaseBand.lean#L20) then tests the top eigenvalue of the compression. [`rapid_of_link`](./LinkPenalty.lean#L87) gives the uniform trace-tail estimate under this variation inequality and the finite cutoff condition.

## Approaching the supremum in arbitrary dimensions

[`Matching`](./Matching.lean#L8) records the partner of each block on one side. [`Regulation`](./Regulation.lean#L12) specifies both matchings and the geometric parameters. [`RegularCoefficients`](./OptimalPhaseBound.lean#L18) requires orthonormality and a lower Gram inequality on each side.

[`Regulation.optimum`](./ScoreSupremum.lean#L17) takes the supremum over unit mass tuples of all finite square sizes and all finite cutoffs. [`Regulation.unit_bound`](./ScoreScale.lean#L87) bounds this supremum, and [`Regulation.score_le`](./ScoreSupremum.lean#L38) extends the bound by homogeneity. At a fixed size [`gramFloor_near`](./PolarFloor.lean#L59) uses polar factors to approximate any tuple by blocks with both Gram matrices above a common positive floor. [`isCompact_gramDomain`](./PeakCompact.lean#L29) gives compactness with this floor and a mass bound. A squared penalty on the mass allows small phase variations without renormalization.

[`objective_phase`](./PhaseTuple.lean#L72) handles the full Hermitian cost. [`Regulation.penalty_phase`](./LinkPhase.lean#L56) treats the affected pair on each side. At a constrained maximum, [`Regulation.Peak.phaseBound`](./OptimalPhaseBound.lean#L62) yields the phase inequality. Taking adjoints exchanges the two matchings. [`Regulation.near_peak_tails`](./NearPeak.lean#L43) gives arbitrarily accurate near-maximizers with a common family of trace-tail bounds under the regular coefficient hypotheses.

## Comparable Grams and removal of the perturbations

[`gram_repair`](./GramRepair.lean#L20) uses a contraction to meet the inequalities on both sides at once. [`repair_blocks`](./RepairLift.lean#L40) realizes the corrected Grams with fixed polar unitaries. [`Regulation.Tails.repair`](./PeakRepair.lean#L33) bounds the increase in mass and the squared Hilbert–Schmidt displacement. The penalty increases weakly. [`objective_change`](./ScoreDisplacement.lean#L30) bounds the change in the original objective independently of block size.

[`Regulation.comparable_approx`](./ComparableApprox.lean#L15) gives near-extremizers with the comparison factor $p^n$. For any $r>0$, at all sufficiently large $n$ the errors in mass and score are at most $r^n$, and the cutoff can be chosen arbitrarily large.

[`OrthogonalMap.regular_flag`](./FlagRegular.lean#L38) obtains both Gram lower bounds from private coordinates. At zero weight the extra coordinates act by isometries. [`remove_flags`](./FlagContinuous.lean#L76) passes to zero weight by projecting a closed set along the compact space of scalar witnesses.

[`near_diagonal_upper`](./ShiftedCost.lean#L45) works with diagonal approximants of arbitrary mass. [`Regulation.remove_penalty`](./DiagonalLimit.lean#L48) takes the penalty weight to zero under [`Regulation.Approximable`](./DiagonalLimit.lean#L14), which requires near-optimal tuples at arbitrarily small distance from diagonal tuples. [`twoBlock_of_cycle`](./ScalarCycles.lean#L40) and [`sixBlock_of_cycle`](./ScalarCycles.lean#L44) reduce the two parts of Lemma S1 to [`PairApprox`](./ScalarCycles.lean#L32) and [`HexagonApprox`](./ScalarCycles.lean#L37), respectively. Both are proved below.

## First variation at a variable cutoff

[`Regulation.samples_exist`](./Samples.lean#L39) selects a sequence with invertible blocks and a comparison scale $x_j$ tending to zero. The gap and mass error are bounded by $x_j^j$. [`DecayScale.Fast`](./DecayScale.lean#L19) means eventual domination by every fixed positive power of this scale. [`DecayScale.Moderate`](./DecayScale.lean#L22) allows a fixed inverse power.

[`Regulation.score_tail`](./PenaltyTail.lean#L65) controls the loss at another cutoff by a multiple of $(\sqrt p/q)^N$. [`Regulation.Samples.adaptive_power`](./Adaptive.lean#L57) chooses the cutoff after a rapidly decaying error is specified. [`Regulation.approximable_of_samples`](./SampleLimit.lean#L57) reduces diagonal approximation to the corresponding limit along the selected sequences.

[`rowLink_gain`](./RowGain.lean#L21) rewrites a horizontal mixing term as a gain and a scalar quadratic correction. [`Regulation.split_score`](./ScaleScore.lean#L51) includes both orientations and the original coefficient map. [`Regulation.first_abs`](./FirstVariation.lean#L69) bounds the first variation in absolute value using the two opposite directions. Under $p\leq q^{128}$, [`Regulation.Samples.first_rate`](./FirstRate.lean#L34) uses the step $q^{32N}$. [`Regulation.Samples.stationary`](./Stationary.lean#L35) proves rapid decay for every sequence of directions of polynomially bounded total squared norm.

## Two-copy variation and spectral moments

For a rectangular matrix $V$ the perturbation has diagonal blocks $V,bV$ and upper off-diagonal block $hZ$. [`svd_exists`](./SVDBasis.lean#L58) uses the positive singular values, allowing an empty support. If both Grams of $Z$ are bounded by $r$ times the corresponding Grams of $V$, [`SVDBasis.compress_trial`](./SVDGrams.lean#L80) preserves the entropy functional under restriction to those supports.

[`cubic_trace`](./CubicTrace.lean#L26) controls the Taylor remainder by a relative order bound. [`SVDBasis.expansion`](./TrialExpansion.lean#L44) gives the quadratic coefficient for $b>0$, $0<\eta\leq 1/6$ and $h^2r\leq\eta^2b^2$. The absolute error is at most $28\eta^3(1+b^2)\operatorname{Tr}(VV^*)$. [`twoCopy_zero`](./TrialZero.lean#L20) and [`cost_trial`](./TrialZero.lean#L39) give the unperturbed value and the exact quadratic cost.

The coefficient uses the kernel $k(z)=z/(1-e^{-z})$ with $k(0)=1$. [`SVDBasis.moment_abs_exp`](./FrequencyMoment.lean#L46) controls the exponential moment of the absolute log difference. [`kernel_integral`](./KernelIntegral.lean#L22) retains a common constant for the integration interval. [`SVDBasis.kernel_moment_integral`](./MomentIntegral.lean#L39) recovers the quadratic and linear moments with an error at most $24e^{-R/2}r\operatorname{Tr}(VV^*)$ on $[-R,R]$.

## Second variation for block maps

[`G_combine_trial`](./TrialCombine.lean#L25) regroups the two copies by isometries. [`GainMap.expansion`](./GainExpansion.lean#L40) subtracts the single-block values with their exact weights. Orthogonality cancels the common mass terms. [`GainMap.quadratic_pair`](./LogResidual.lean#L42) separates the squared norm of the logarithmic residual from a cross term. [`GainMap.profile_integral`](./GainProfile.lean#L68) includes both terms and the linear moment.

[`centered_direction`](./CenteredDirection.lean#L23) and [`GainMap.left_small`](./CenterGain.lean#L40) control the action of a difference of logarithms on a small direction. [`logDiff_small`](./LogDirection.lean#L49) gives a second-moment bound under two relative Gram inequalities. [`GramLowerBound.transfer`](./CombinedGram.lean#L18) transfers the left inequality to an assembled matrix. [`Respects.combine_act`](./LabelAction.lean#L41) and [`Respects.right_gram`](./CombinedGram.lean#L44) give the module identity and the opposite inequality for a label action. The gradient pairings are [`GainMap.right_velocity`](./ActVelocity.lean#L50) and [`GainMap.left_velocity`](./ActVelocity.lean#L55).

Put $r=q^N$, $R=-6\log r$ and $h=r^{24}$. [`Regulation.Samples.Cut.moderate_window`](./CutWindow.lean#L57) bounds $R$ on the chosen sequence. [`Regulation.area_upper`](./AreaUpper.lean#L46) bounds the integral of the actual finite difference divided by $h^2$ after summing over all components, with the shifted cost kept explicit. [`GainMap.area_estimate`](./AreaEstimate.lean#L16) compares a single such integral with the integrated quadratic form. It allows a change of direction of Hilbert–Schmidt size at most $r^{128}$ to obtain the relative Gram inequalities.

## Vanishing of the component residuals

[`CycleData`](./CycleData.lean#L15) records the support constraints on the two coefficient labels and on the cost, the regularity bound and Hermiticity. [`pair_data`](./CycleData.lean#L23) checks them for the flagged two-block family with arbitrary Hermitian cost. [`six_data`](./CycleData.lean#L37) checks them for the six positions with diagonal cost. [`CycleData.component`](./ComponentData.lean#L42) proves the corresponding support and Gram bounds for every component.

For a sequence of tuples $Y$, [`Probe`](./Probe.lean#L17) uses actions $N$ and $W$ constant on each row and column, respectively. Its two directions are $D_i=N_iY_i$ and $T_i=Y_iW_i^*$. The actions and the relative Gram bounds have polynomial growth, and the distance between the directions decays rapidly. [`Actions.fit`](./FitDirection.lean#L46) selects one of the two directions at each component. [`Comparison.weighted_error`](./ComparisonFormula.lean#L67) bounds the error after division by the cutoff rate. [`Comparison.weighted_error_sq`](./ComparisonFormula.lean#L62) also allows division by the square of that rate. [`Regulation.negligible_difference`](./NegligibleSum.lean#L29) takes account of the changing number and weights of the components.

Write $L_S(T)$ and $R_S(D)$ for the differences between applying the left and right Gram logarithms before and after assembly, in the order defined in [`leftLog`](./LogResidual.lean#L19) and [`rightLog`](./LogResidual.lean#L22). [`Regulation.model_cost`](./ModelCost.lean#L61) separates the sum of $\|L_S(T)-R_S(D)\|_{\mathrm{HS}}^2$ from the first variations and cost errors. [`Regulation.Samples.Probe.fast_sum`](./ProbeSum.lean#L46) proves rapid decay of this weighted sum for $p\le q^{128}$. [`Regulation.Samples.Probe.fast_jump`](./ProbeJump.lean#L29) extracts every fixed component, including each horizontal and vertical pair.

## Commutators on row and column links

At weight one, [`linkBlock_leftLog`](./PairLog.lean#L19) and [`linkBlock_rightLog`](./PairLog.lean#L31) express the two blocks through the logarithm of the sum of the two row Grams. [`link_log_bound`](./LinkControl.lean#L31) controls the error from replacing $T$ by $D$, and [`gram_transfer`](./LinkControl.lean#L14) compares the weights. Subtraction eliminates the common logarithm in [`link_comm`](./LinkCommutator.lean#L41).

With $A_i=Y_iY_i^*$ and $B_i=Y_i^*Y_i$, [`Probe.row_comm`](./ProbeLinks.lean#L17) gives rapid decay of $\|[\log A_i-\log A_k,N_i]Y_i\|_{\mathrm{HS}}$ for a row pair $i,k$. The identity [`GainMap.dual_jump`](./DualJump.lean#L38) interchanges the two actions under adjunction. For a column pair, [`Probe.col_comm`](./ProbeLinks.lean#L24) then gives rapid decay of $\|[\log B_i-\log B_k,W_i]Y_i^*\|_{\mathrm{HS}}$.

## Transport around one cycle

A [`Wire`](./Intertwiner.lean#L12) from $X$ to $Y$ consists of two polynomially bounded matrix sequences satisfying $LX=YR$. The relation [`Wire.Same`](./Intertwiner.lean#L60) measures their difference on $X$ in Hilbert–Schmidt norm. It is stable under composition on either side. [`rowBridge`](./SampleBridge.lean#L13) and [`colBridge`](./SampleBridge.lean#L30) give the invertible changes of coordinates, using [`row_change_bound`](./LinkInverse.lean#L23) and [`col_change_bound`](./LinkInverse.lean#L34) for the norm bounds.

[`pair_cycle`](./Orbits.lean#L27) and [`hex_cycle`](./Orbits.lean#L33) verify the alternating orders at every root. [`Regulation.Samples.single`](./SingleCycle.lean#L59) identifies one loop operator $B$ for which commutation with $B$ up to rapidly vanishing error is necessary and sufficient for a root action to extend to a [`Compatible`](./Compatible.lean#L15) family. [`Central.extend`](./Central.lean#L16) uses this characterization twice. [`Central.mutual`](./Central.lean#L24) proves mutual commutation for actions commuting with all compatible families.

[`Compatible.probe`](./FamilyProbe.lean#L34) chooses representatives with exact agreement on each row or column while keeping the prescribed root values. The two logarithmic estimates [`Compatible.row_log`](./FamilyLinks.lean#L42) and [`Compatible.col_log`](./FamilyLinks.lean#L50) therefore apply to every compatible family. [`Optimal.log_laws`](./FamilyLinks.lean#L64) derives both logarithmic commutators from near-optimality for the discrete objective. The subsequent transport argument uses these two estimates and the single-cycle condition.

## Logarithmic derivatives and compatibility

In the [`SquareFrame`](./SquareFrame.lean#L14) of each invertible block, partition the logarithms of the squared singular values into intervals of width $t$. [`binMask_norm`](./MaskNorm.lean#L27) gives operator norm contraction for matched bins. [`logMask_norm`](./LogMask.lean#L61) bounds multiplication by the log difference on equal and neighboring bins by $9t$. The common entrywise rule [`SquareFrame.cut_map`](./MaskedDirection.lean#L50) preserves the exact identity $LX=YR$ on both sides.

[`transport_moment`](./MixedMoment.lean#L46) controls the discarded entries in terms of the two operator norms and the two Hilbert–Schmidt masses. [`SquareFrame.cut_error`](./MaskedError.lean#L45) supplies the factor $8\exp(-t/2)$ for the squared error. At reciprocal comparison scale this is rapidly decreasing by [`DecayScale.exp_fast`](./ScaleExponential.lean#L18).

[`Wire.derivative_truncate`](./WireDerivative.lean#L55) constructs a polynomially bounded representative of the logarithmic derivative. [`Wire.Same.log`](./WireContinuity.lean#L34) allows equivalent representatives at a vertex. [`Compatible.derivative`](./DerivedFamily.lean#L14) applies the row and column estimates to show that the resulting family is compatible.

## Commutation with the positive square root

For $A=XX^*$, [`log_root_bound`](./LogRootBound.lean#L30) and [`ip_double`](./CommutatorTrace.lean#L13) give the dimension-independent [`root_trace`](./RootTrace.lean#L27) inequality

$$
4\|[A^{1/2},M]\|_{\mathrm{HS}}^2
\le \operatorname{Re}\operatorname{Tr}\bigl(A[[\log A,M],M^*]\bigr).
$$

[`Central.root_left`](./CentralRoots.lean#L32) and [`Central.root_right`](./CentralRoots.lean#L42) apply the compatible derivative to a central action whose adjoint also has a central representative. The opposite directions of a link supply this pair by [`Bridge.source_adj_L`](./BridgeLog.lean#L31) and [`Bridge.source_adj_R`](./BridgeLog.lean#L40). [`Regulation.Samples.row_root`](./LocalRoot.lean#L29) and [`Regulation.Samples.col_root`](./LocalRoot.lean#L48) conclude that the positive square root at each endpoint commutes, up to rapidly vanishing Hilbert–Schmidt error, with the log difference on that link.

## Unitary transport along each link

For positive definite $A,B$ with $rA\le B$ and $rB\le A$, where $0<r\le1$, put $D=\log A-\log B$. Integrating the derivative of the path in [`blendPath`](./BlendPath.lean#L15) gives [`root_exponential`](./BlendEstimate.lean#L28)

$$
\left\|A^{1/2}-e^{D/2}B^{1/2}\right\|_{\mathrm{HS}}
\le \frac{1}{2r^{3/2}}\left\|[A^{1/2},D]\right\|_{\mathrm{HS}}.
$$

The bound on the right is independent of the matrix size. [`LogBound.comm_weighted`](./WeightedStep.lean#L12) controls the error when the exponential passes through an action under a weight. For polar decompositions $X_i=H_iU_i$, the left change of coordinates from $i$ to $k$ is the identity along rows and $U_kU_i^*$ along columns. [`Compatible.unit_col`](./ColumnTransport.lean#L15) verifies the column case. [`UnitTransport.central`](./UnitTransport.lean#L49) transports central actions along arbitrary paths. [`UnitTransport.loop`](./UnitTransport.lean#L53) proves that the action of a closed path is itself central.

## A common weight for the entire cycle

Fix a vertex $o$ and put $H=(X_oX_o^*)^{1/2}$. [`Paired`](./PairedAction.lean#L14) records central representatives of both an action and its adjoint, with estimates under the same weight. [`Paired.transport`](./PairedTransport.lean#L19) preserves this property. The two orientations of a column link require a change of side, verified by [`Wire.polar_same`](./PolarAction.lean#L31). The resulting generators include the logarithmic differences of both types of links and the unitaries around closed paths.

Adjoin the exponentials of the bounded logarithmic differences and take finite sums, scalar multiples and products. [`Generated.adj`](./PathAlgebra.lean#L25), [`Generated.controlled`](./PathAlgebra.lean#L43) and [`Generated.comm`](./PathAlgebra.lean#L63) show that this algebra is closed under adjoints, its elements have polynomially bounded operator norm, and $[H,M]$ and $[M,N]H$ decay rapidly in Hilbert–Schmidt norm. [`RootPath.step`](./RootPath.lean#L24) propagates a product representation along a path from $o$.

Choose a common left unitary $L_i$ on each matched row and a common right unitary $R_i$ on each matched column. [`Hypotheses.path_image`](./PathImage.lean#L40) gives elements $M_i$ of the algebra such that

$$
\|L_i^* X_i R_i-M_i H\|_{\mathrm{HS}}
$$

decays faster than every fixed power of the scale. The discrepancy between the two choices of paths is absorbed into $M_i$ using the central action of a closed path.

## Simultaneous approximation and removal of the perturbations

[`Gauge.score`](./ScoreGauge.lean#L66) proves exact invariance of each finite regulated objective under the matched row and column changes of coordinates. To obtain a common eigenbasis, split the $M_i$ into Hermitian parts and consider a Hermitian member $X$ together with tests $Y$ drawn from $H$ and the products $M_i H$.

In an eigenbasis of $X$, divide the real line into fine bins of width $t>0$ and group $n$ consecutive bins. For the $n$ possible offsets, [`binIndex_split`](./OffsetBins.lean#L53) shows that two eigenvalues less than $t$ apart can be separated at most once. With $P_p$ the pinching for offset $p$, [`cut_sum`](./BinAverage.lean#L48) gives

$$
\sum_{p=0}^{n-1}\|Y-P_p(Y)\|_{\mathrm{HS}}^2
\le \frac n{t^2}\|[X,Y]\|_{\mathrm{HS}}^2+\|Y\|_{\mathrm{HS}}^2.
$$

[`pinching_exists`](./FinitePinching.lean#L13) chooses a common offset for the tests. [`fast_pinching`](./FastPinching.lean#L25) lets the width depend on the commutator errors. Each step rounds one observable to a constant on each group, pinches the weight and the other observables, and preserves earlier exact commutations. [`AlmostFamily.simultaneous`](./RoundAll.lean#L53) iterates this construction and applies [`joint_frame`](./JointBasis.lean#L50) to the commuting approximants.

[`Hypotheses.product_diagonal`](./PathDiagonal.lean#L27) recombines the Hermitian parts. [`Hypotheses.diagonal_limit`](./SampleDiagonal.lean#L29) absorbs the common eigenbasis into both changes of coordinates. The finite-penalty comparisons [`pair_approx`](./FiniteComparison.lean#L19) and [`hexagon_approx`](./FiniteComparison.lean#L23) are auxiliary results. Both parts of Lemma S1 use the [continuous regularization](./README.md#s3-maximizers-and-repair).

## Frequency transport on the approximating sequence

The formalization obtains the link estimates first at the level of logarithms. The estimates below recover the entire interval of frequencies for the same sequence. They allow non-Hermitian operators.

* [`LinkActions`](./LinkActions.lean#L19) states the three operator bounds and the approximate intertwining equation. [`compatible`](./LinkActions.lean#L52) converts these assumptions into the exact pairs used in the cycle argument.
* [`power_diag`](./FrequencyFlow.lean#L38) identifies $A^{it}$ by spectral calculus. [`power_gap`](./FrequencyCommutator.lean#L34) controls the commutator after right multiplication by $A^{1/2}$. The path in [`path_deriv`](./FrequencyPath.lean#L33) interpolates between the exponential of a log difference and the product of the two imaginary powers. [`interval_bound`](./FrequencyBound.lean#L45) estimates the discrepancy independently of the block size.
* [`link_transport`](./FrequencyTransfer.lean#L59) carries the comparison through a weighted action. [`Compatible.row_frequency`](./LinkFrequency.lean#L38) and [`Compatible.col_frequency`](./LinkFrequency.lean#L47) treat the two orientations at every vertex with the appropriate polar change of coordinates.
* [`propagator_eq`](./ModularTransport.lean#L45) gives $P_{ki}(t)=A_k^{it}V_{ki}A_i^{-it}$. [`propagator_unit`](./ModularTransport.lean#L49) and [`propagator_reverse`](./ModularTransport.lean#L57) give unitarity and reversal. [`uniform_transport`](./UniformTransport.lean#L48) quantifies over every link, source vertex and $|t|\le b$ after the same cutoff. [`UniformActions.transport`](./UniformTransport.lean#L26) also allows the actions to range over an arbitrary family satisfying common bounds.
