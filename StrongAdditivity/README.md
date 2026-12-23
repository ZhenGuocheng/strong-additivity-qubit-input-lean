# Lean proof guide

**Strong additivity of minimum output von Neumann entropy for all qubit-input channels**

Guocheng Zhen and Xin Wang

## The bipartitions

A state $\omega$ has type `State ((B × E) × (D × F))`. The map [`groupPairs`](./Wires.lean) permutes it to `State ((B × D) × (E × F))`. Theorem 1 asks for

$$
E_F(\omega_{BE})+E_F(\omega_{DF})\le E_F(\omega_{BD:EF}).
$$

For $K=\operatorname{supp}\omega_{BE}$, [`Eligible`](./Support.lean#L120) means $\dim K\le2$ or every vector in $K$ has Schmidt rank at most two. The latter quantifies over all linear combinations.

## Unconditional results

All names below are in `StrongAdditivity`. Each link opens the proof.

| Mathematical statement | Lean declaration |
| --- | --- |
| Natural-log spectral formula, including zero eigenvalues | [`entropy_spectral`](./Entropy.lean#L19) |
| Concavity and subadditivity | [`entropy_concave`](./EntropyBounds.lean#L16), [`entropy_subadditive`](./EntropyBounds.lean#L26) |
| Marginal rank equals Schmidt rank | [`rank_left`](./Support.lean#L105) |
| Spectral decomposition of a state | [`spectral_mix`](./Mixture.lean#L96) |
| Support of each positive-weight term lies inside the support of the average | [`Law.supp_le_mix`](./Inheritance.lean#L18) |
| Compactness of the family of finite averages | [`isCompact_hull`](./Convex.lean#L96) |
| Separation by arbitrary linear costs, including boundary states | [`hull_cost_le_of_tests`](./Convex.lean#L131), [`EF_le_of_tests`](./Formation.lean#L73) |
| Existence of a minimizing pure-state ensemble | [`roof_attained`](./Roof.lean#L95), [`EF_attained`](./Formation.lean#L48) |
| Convexity and pure-state value of entanglement of formation | [`EF_convex`](./Formation.lean#L58), [`EF_pure`](./Formation.lean#L64) |
| Upper bound on products in Corollary 3 | [`EF_subadditive`](./Strong.lean#L98) |

| Further unconditional result | Lean declaration |
| --- | --- |
| Theorem 1 when the joint marginal has rank one | [`strong_rank_one`](./RankOne.lean#L51) |
| Local discarding, zero formation and the case $u\le1$ | [`EF_discard`](./Discard.lean#L63), [`strong_of_zero`](./Discard.lean#L84), [`strong_upper_one`](./Discard.lean#L108) |
| Existence of a pure minimizer and characterization of failure | [`pure_minimizer`](./Inputs.lean#L65), [`failure_iff`](./Inputs.lean#L79) |
| Exact support of a dilation and pullback of ensembles | [`supp_lift`](./Isometry.lean#L73), [`pullback_ensemble`](./Isometry.lean#L107) |
| Fixed-average Matsumoto–Shimono–Winter formula | [`msw`](./Inputs.lean#L117) |
| Pure-output ranks on an arbitrary input subspace | [`upperRank_image_iff`](./Criteria.lean#L90) |
| Pure output as a compression of the Choi matrix | [`output_is_choi_slice`](./Choi.lean#L21) |

| Witnesses and asymptotic formulas | Lean declaration |
| --- | --- |
| Compression onto both Schmidt supports preserves the output | [`compress_witness`](./Compression.lean#L60) |
| Testing equal input dimensions at most two is equivalent to testing Schmidt rank at most two | [`qubit_iff_schmidt_two`](./Counterexamples.lean#L16) |
| Subadditivity of the block formation entropy and existence of its rate | [`blockEF_subadditive`](./Powers.lean#L96), [`EC_limit`](./Powers.lean#L105) |
| Pure ensembles attain both the fixed-average and global Holevo optima | [`fixed_attained`](./Holevo.lean#L39), [`chi_attained`](./Holevo.lean#L81) |
| Product lower bound on Holevo information | [`chi_superadd`](./ChiAdditivity.lean#L34) |
| Operational classical capacity equals the regularized Holevo information in nats | [`capacity_limit`](./Capacity.lean#L26) |

## Proof for a qubit input

1. [`rank_expansion`](./Expansion.lean#L107) writes a pure input in an orthonormal frame with as many columns as the rank of the marginal. [`EF_le_retained`](./Branches.lean#L108) identifies the mean entanglement after measuring in this frame as an upper bound on the second roof.
2. [`two_block`](./CycleClosure.lean#L11) proves [`TwoBlockEstimate`](./Scalar.lean#L45), the normalized two-block comparison of Lemma S1(i). It compares the objective at an arbitrary pair of rectangular blocks with some scalar pair, for each Hermitian cost. A normalized tuple has type `PureVector (Fin 2 × (D × F))`.
3. [`hermitian_cost`](./Costs.lean#L43) represents each separating real linear functional by a Hermitian trace cost. [`kl_bound`](./Scalar.lean#L104) absorbs the diagonal logarithms and retains the classical relative entropy. This step uses separation of a point below the roof.
4. [`rank_two_retained`](./RankTwo.lean#L20) removes the nonnegative KL term. [`strong_of_pure`](./Strong.lean#L74) lifts a pure-state estimate to a mixed-state estimate.
5. [`Parallel.lean`](./Parallel.lean) transports the state inequality through two Stinespring isometries on arbitrary joint inputs.

### The supporting cost in Section S1

[`support_cone`](./SupportingCone.lean#L16) applies the Riesz extension theorem to a homogeneous epigraph. [`shift_by_full`](./RoofInterior.lean#L23) proves the interior condition by shifting each Hermitian direction by a multiple of the full-rank state. [`roof_support`](./RoofSupporting.lean#L45) obtains the supporting functional at the minimum of the convex roof. [`kl_support`](./LogCharge.lean#L14) represents it by a Hermitian matrix $H$. [`logCharge`](./LogCharge.lean#L27) uses $-H-\operatorname{diag}(\log p)$, and [`logCharge_scalar`](./LogCharge.lean#L40) and [`logCharge_blocks`](./LogCharge.lean#L46) compute the two objectives for that cost. [`supported_kl`](./AffineKL.lean#L14) applies Lemma S1(i) to this pair. [`supported_retained`](./AffineKL.lean#L23) drops the nonnegative relative entropy in the roof.

## Matrix formulation of Lemma S1

The matrix proof uses $g(P)=\operatorname{Tr}(P\log P)$ via continuous functional calculus for $t\log t$ and $G(X)=g(XX^*)$. With $\mathcal K Y=\sum_i K_i\otimes Y_i$, the objective is

$$
J_0(Y)=G(\mathcal K Y)-\sum_iG(Y_i)-\operatorname{Re}\sum_{i,j}C_{ij}\operatorname{Tr}(Y_i^*Y_j).
$$

| Step | Verified declaration |
| --- | --- |
| Normalization and the zero-block convention | [`g_scaled_state`](./XLogX.lean#L70), [`G_branch`](./XLogX.lean#L85) |
| Rectangular blocks, complex overlaps and a real Hermitian cost | [`block_gram`](./Blocks.lean#L47), [`blockCost_real`](./Blocks.lean#L89), [`combine_eq`](./Blocks.lean#L104) |
| Equality with the entropy formulation at each tuple | [`J₀_eq`](./Objective.lean#L21), [`Jscalar_eq`](./Objective.lean#L33) |
| Attainment of the scalar maximum | [`scalar_maximum`](./Objective.lean#L55) |
| Equivalence of [`MatrixTwoBlock`](./Objective.lean#L75) with the two-block comparison | [`twoBlock_iff_matrix`](./Objective.lean#L84) |
| Direct sums and scalar homogeneity | [`G_blockDiagonal`](./DirectSum.lean#L35), [`Jscalar_normalized`](./ScalarScaling.lean#L60) |
| Lemma S1 for diagonal tuples with arbitrary numbers of blocks | [`diagonal_average`](./Diagonal.lean#L55), [`scalarDominance_diagonal`](./Diagonal.lean#L73) |
| Conditional entropy representation and uniform continuity over all block sizes | [`blockObjective_conditional`](./Conditionals.lean#L64), [`uniform_blocks`](./Uniform.lean#L47) |
| Normalized trace distance after deleting off-diagonal mass | [`truncate_distance`](./Truncation.lean#L62) |
| Rectangular isometric changes of coordinates and padding to square blocks | [`J₀_transport`](./Padding.lean#L36), [`dominance_of_square`](./Padding.lean#L57) |

[`dominance_of_approx`](./Approximation.lean#L46) proves the limiting step given [`DiagonalApprox`](./Approximation.lean#L21). This last hypothesis requires tuples of arbitrarily small off-diagonal mass whose objective approaches or exceeds the given value. For the two cycles the proof below constructs diagonal approximations at the level of the regulated objective, before removing the perturbations.

### Uniform estimates for the variations

For orthogonal coefficients with squared norms $q_i$ the functional [`blockGain`](./BlockVariation.lean#L16) is $G(\sum_i K_i \otimes Y_i)-\sum_i q_i G(Y_i)$. [`deriv_blockGain`](./BlockVariation.lean#L38) applies at all ranks. [`defect_holder`](./HolderDefect.lean#L42) controls the change of its gradient and [`blockGain_taylor`](./BlockTaylor.lean#L20) gives an explicit first-order remainder of order $t^{3/2}$ for $0\leq t\leq 1$. On a fixed ball the constants depend only on the number of coefficients and the number of coefficient rows, uniformly for $q_i\leq1$.

The proof centers every logarithm at a common reference. [`gamma_shift`](./LogShift.lean#L39) bounds the squared Hilbert–Schmidt norm of $(\log H-\log XX^*)X$ by $\operatorname{Tr}(H-XX^*)$ for $H\geq XX^*$ positive definite, using zero on the kernel. [`gamma_relative`](./RelativeGradient.lean#L25) controls changes in the centered gradient. [`common_reference`](./CommonReference.lean#L32) gives a reference with trace bounded independently of the auxiliary dimensions.

[`avg_log_diff`](./LogPairing.lean#L31) and [`avg_sandwich`](./HessianOrder.lean#L18) represent the logarithm difference and the entropy Hessian by integrals on the unit interval. [`logForm_antitone`](./HessianOrder.lean#L50) and [`logForm_gap`](./HessianGap.lean#L32) control the change of curvature under positive perturbations. [`trace_taylor`](./TraceTaylor.lean#L40) gives two-sided remainder bounds from relative matrix inequalities.

### From logarithm bounds on spectral bands to trace tails

For positive definite $X$ and positive semidefinite $E$, [`BandControl`](./BandPressure.lean#L18) bounds the compression of $\log(X+p^k E)-\log X$ to each band $[\ell,\ell/p]$ by $Cq^k I$. With a fixed positive lower bound for $X$, [`choose_band_cutoff`](./FiniteBands.lean#L63) and [`band_of_finite`](./FiniteBands.lean#L36) reduce this condition to finitely many tests on a common upper bound. The constrained maxima below satisfy these tests.

[`middle_compressed_le`](./BandResolvent.lean#L47) converts a logarithm bound into an estimate for a parallel sum. [`BandControl.above`](./BandPressure.lean#L59) and [`BandControl.below`](./BandPressure.lean#L85) give distinct geometric rates on opposite sides of the resolvent shift. [`sum_compressions`](./BandSum.lean#L19) combines the bounds even when bands overlap, yielding [`BandControl.green`](./BandTail.lean#L24).

[`green_direction`](./PencilGap.lean#L56) tests the resolvent difference on positive eigendirections of the pencil. The recurrence [`excess_step`](./TraceTail.lean#L31) then gives [`rapid_of_band`](./BandTail.lean#L62). For every $r>0$ there is a dimension-independent $B$ such that $\operatorname{Tr}(p^n E-X)_+\le B r^n\operatorname{Tr}E$ for every $n$ under the band hypothesis.

### Finite penalties and phase variations

[`linkPenalty`](./LinkPenalty.lean#L14) uses both orders of a pair of Gram matrices and a finite sum of scales $p^k$ with weights $q^{-k}$. [`g_increment`](./EntropyOrder.lean#L72) and [`g_convex`](./EntropyOrder.lean#L45) apply on the closed positive cone. They yield nonnegativity, monotonicity in the cutoff and [`linkPenalty_le`](./MixBounds.lean#L59), a uniform upper bound for $\sqrt p<q<1$.

[`LowerCurve`](./LowerCurve.lean#L13) records a lower bound on the symmetric second difference. [`quadratic_g`](./QuadraticEntropy.lean#L45) computes the second variation along a positive definite quadratic pencil. Combining [`mixGain_variation`](./MixVariation.lean#L41) over the scales gives [`linkPenalty_variation`](./LinkPenalty.lean#L75).

For $Y\mapsto Y(I+itP)$ with $P=P^*$, [`phase_left`](./PhaseGram.lean#L32) and [`phase_preserves`](./PhaseGram.lean#L72) preserve a fixed positive lower bound on both Gram matrices. [`phase_base`](./PhaseBase.lean#L47) bounds the loss from the full matrix and the varied block under the stated lower bound on the full Gram matrix. The argument allows the latter to have a kernel.

[`PhaseBound`](./PhaseBand.lean#L15) expresses the second variation inequality for the gradient on one link. [`quadratic_loss`](./BandQuadratic.lean#L64) controls the commutator term on a band. [`PhaseBound.band`](./PhaseBand.lean#L20) then tests the top eigenvalue of the compression. [`rapid_of_link`](./LinkPenalty.lean#L87) gives the uniform trace-tail estimate under this variation inequality and the finite cutoff condition.

### Approaching the supremum in arbitrary dimensions

[`Matching`](./Matching.lean#L8) records the partner of each block on one side. [`Regulation`](./Regulation.lean#L12) specifies both matchings and the geometric parameters. [`RegularCoefficients`](./OptimalPhaseBound.lean#L18) requires orthonormality and a lower Gram inequality on each side.

[`Regulation.optimum`](./ScoreSupremum.lean#L17) takes the supremum over unit mass tuples of all finite square sizes and all finite cutoffs. [`Regulation.unit_bound`](./ScoreScale.lean#L87) bounds this supremum, and [`Regulation.score_le`](./ScoreSupremum.lean#L38) extends the bound by homogeneity. At a fixed size [`gramFloor_near`](./PolarFloor.lean#L59) uses polar factors to approximate any tuple by blocks with both Gram matrices above a common positive floor. [`isCompact_gramDomain`](./PeakCompact.lean#L29) gives compactness with this floor and a mass bound. A squared penalty on the mass allows small phase variations without renormalization.

[`objective_phase`](./PhaseTuple.lean#L72) handles the full Hermitian cost. [`Regulation.penalty_phase`](./LinkPhase.lean#L56) treats the affected pair on each side. At a constrained maximum, [`Regulation.Peak.phaseBound`](./OptimalPhaseBound.lean#L62) yields the phase inequality. Taking adjoints exchanges the two matchings. [`Regulation.near_peak_tails`](./NearPeak.lean#L43) gives arbitrarily accurate near-maximizers with a common family of trace-tail bounds under the regular coefficient hypotheses.

### Comparable Grams and removal of the perturbations

[`gram_repair`](./GramRepair.lean#L20) uses a contraction to meet the inequalities on both sides at once. [`repair_blocks`](./RepairLift.lean#L40) realizes the corrected Grams with fixed polar unitaries. [`Regulation.Tails.repair`](./PeakRepair.lean#L33) bounds the increase in mass and the squared Hilbert–Schmidt displacement. The penalty increases weakly. [`objective_change`](./ScoreDisplacement.lean#L30) bounds the change in the original objective independently of block size.

[`Regulation.comparable_approx`](./ComparableApprox.lean#L15) gives near-extremizers with the comparison factor $p^n$. For any $r>0$, at all sufficiently large $n$ the errors in mass and score are at most $r^n$, and the cutoff can be chosen arbitrarily large.

[`OrthogonalMap.regular_flag`](./FlagRegular.lean#L38) obtains both Gram lower bounds from private coordinates. At zero weight the extra coordinates act by isometries. [`remove_flags`](./FlagContinuous.lean#L76) passes to zero weight by projecting a closed set along the compact space of scalar witnesses.

[`near_diagonal_upper`](./ShiftedCost.lean#L45) works with diagonal approximants of arbitrary mass. [`Regulation.remove_penalty`](./DiagonalLimit.lean#L48) takes the penalty weight to zero under [`Regulation.Approximable`](./DiagonalLimit.lean#L14), which requires near-optimal tuples at arbitrarily small distance from diagonal tuples. [`twoBlock_of_cycle`](./ScalarCycles.lean#L40) and [`sixBlock_of_cycle`](./ScalarCycles.lean#L44) reduce the two parts of Lemma S1 to [`PairApprox`](./ScalarCycles.lean#L32) and [`HexagonApprox`](./ScalarCycles.lean#L37), respectively. Both are proved below.

### First variation at a variable cutoff

[`Regulation.samples_exist`](./Samples.lean#L39) selects a sequence with invertible blocks and a comparison scale $x_j$ tending to zero. The gap and mass error are bounded by $x_j^j$. [`DecayScale.Fast`](./DecayScale.lean#L19) means eventual domination by every fixed positive power of this scale. [`DecayScale.Moderate`](./DecayScale.lean#L22) allows a fixed inverse power.

[`Regulation.score_tail`](./PenaltyTail.lean#L65) controls the loss at another cutoff by a multiple of $(\sqrt p/q)^N$. [`Regulation.Samples.adaptive_power`](./Adaptive.lean#L57) chooses the cutoff after a rapidly decaying error is specified. [`Regulation.approximable_of_samples`](./SampleLimit.lean#L57) reduces diagonal approximation to the corresponding limit along the selected sequences.

[`rowLink_gain`](./RowGain.lean#L21) rewrites a horizontal mixing term as a gain and a scalar quadratic correction. [`Regulation.split_score`](./ScaleScore.lean#L51) includes both orientations and the original coefficient map. [`Regulation.first_abs`](./FirstVariation.lean#L69) bounds the first variation in absolute value using the two opposite directions. Under $p\leq q^{128}$, [`Regulation.Samples.first_rate`](./FirstRate.lean#L34) uses the step $q^{32N}$. [`Regulation.Samples.stationary`](./Stationary.lean#L35) proves rapid decay for every sequence of directions of polynomially bounded total squared norm.

### Two-copy variation and spectral moments

For a rectangular matrix $V$ the perturbation has diagonal blocks $V,bV$ and upper off-diagonal block $hZ$. [`svd_exists`](./SVDBasis.lean#L58) uses the positive singular values, allowing an empty support. If both Grams of $Z$ are bounded by $r$ times the corresponding Grams of $V$, [`SVDBasis.compress_trial`](./SVDGrams.lean#L80) preserves the entropy functional under restriction to those supports.

[`cubic_trace`](./CubicTrace.lean#L26) controls the Taylor remainder by a relative order bound. [`SVDBasis.expansion`](./TrialExpansion.lean#L44) gives the quadratic coefficient for $b>0$, $0<\eta\leq 1/6$ and $h^2r\leq\eta^2b^2$. The absolute error is at most $28\eta^3(1+b^2)\operatorname{Tr}(VV^*)$. [`twoCopy_zero`](./TrialZero.lean#L20) and [`cost_trial`](./TrialZero.lean#L39) give the unperturbed value and the exact quadratic cost.

The coefficient uses the kernel $k(z)=z/(1-e^{-z})$ with $k(0)=1$. [`SVDBasis.moment_abs_exp`](./FrequencyMoment.lean#L46) controls the exponential moment of the absolute log difference. [`kernel_integral`](./KernelIntegral.lean#L22) retains a common constant for the integration interval. [`SVDBasis.kernel_moment_integral`](./MomentIntegral.lean#L39) recovers the quadratic and linear moments with an error at most $24e^{-R/2}r\operatorname{Tr}(VV^*)$ on $[-R,R]$.

### Second variation for block maps

[`G_combine_trial`](./TrialCombine.lean#L25) regroups the two copies by isometries. [`GainMap.expansion`](./GainExpansion.lean#L40) subtracts the single-block values with their exact weights. Orthogonality cancels the common mass terms. [`GainMap.quadratic_pair`](./LogResidual.lean#L42) separates the squared norm of the logarithmic residual from a cross term. [`GainMap.profile_integral`](./GainProfile.lean#L68) includes both terms and the linear moment.

[`centered_direction`](./CenteredDirection.lean#L23) and [`GainMap.left_small`](./CenterGain.lean#L40) control the action of a difference of logarithms on a small direction. [`logDiff_small`](./LogDirection.lean#L49) gives a second-moment bound under two relative Gram inequalities. [`GramLowerBound.transfer`](./CombinedGram.lean#L18) transfers the left inequality to an assembled matrix. [`Respects.combine_act`](./LabelAction.lean#L41) and [`Respects.right_gram`](./CombinedGram.lean#L44) give the module identity and the opposite inequality for a label action. The gradient pairings are [`GainMap.right_velocity`](./ActVelocity.lean#L50) and [`GainMap.left_velocity`](./ActVelocity.lean#L55).

Put $r=q^N$, $R=-6\log r$ and $h=r^{24}$. [`Regulation.Samples.Cut.moderate_window`](./CutWindow.lean#L57) bounds $R$ on the chosen sequence. [`Regulation.area_upper`](./AreaUpper.lean#L46) bounds the integral of the actual finite difference divided by $h^2$ after summing over all components, with the shifted cost kept explicit. [`GainMap.area_estimate`](./AreaEstimate.lean#L16) compares a single such integral with the integrated quadratic form. It allows a change of direction of Hilbert–Schmidt size at most $r^{128}$ to obtain the relative Gram inequalities.

### Vanishing of the component residuals

[`CycleData`](./CycleData.lean#L15) records the support constraints on the two coefficient labels and on the cost, the regularity bound and Hermiticity. [`pair_data`](./CycleData.lean#L23) checks them for the flagged two-block family with arbitrary Hermitian cost. [`six_data`](./CycleData.lean#L37) checks them for the six positions with diagonal cost. [`CycleData.component`](./ComponentData.lean#L42) proves the corresponding support and Gram bounds for every component.

For a sequence of tuples $Y$, [`Probe`](./Probe.lean#L17) uses actions $N$ and $W$ constant on each row and column, respectively. Its two directions are $D_i=N_iY_i$ and $T_i=Y_iW_i^*$. The actions and the relative Gram bounds have polynomial growth, and the distance between the directions decays rapidly. [`Actions.fit`](./FitDirection.lean#L46) selects one of the two directions at each component. [`Comparison.weighted_error`](./ComparisonFormula.lean#L67) bounds the error after division by the cutoff rate. [`Comparison.weighted_error_sq`](./ComparisonFormula.lean#L62) also allows division by the square of that rate. [`Regulation.negligible_difference`](./NegligibleSum.lean#L29) takes account of the changing number and weights of the components.

Write $L_S(T)$ and $R_S(D)$ for the differences between applying the left and right Gram logarithms before and after assembly, in the order defined in [`leftLog`](./LogResidual.lean#L19) and [`rightLog`](./LogResidual.lean#L22). [`Regulation.model_cost`](./ModelCost.lean#L61) separates the sum of $\|L_S(T)-R_S(D)\|_{\mathrm{HS}}^2$ from the first variations and cost errors. [`Regulation.Samples.Probe.fast_sum`](./ProbeSum.lean#L46) proves rapid decay of this weighted sum for $p\le q^{128}$. [`Regulation.Samples.Probe.fast_jump`](./ProbeJump.lean#L29) extracts every fixed component, including each horizontal and vertical pair.

### Commutators on row and column links

At weight one, [`linkBlock_leftLog`](./PairLog.lean#L19) and [`linkBlock_rightLog`](./PairLog.lean#L31) express the two blocks through the logarithm of the sum of the two row Grams. [`link_log_bound`](./LinkControl.lean#L31) controls the error from replacing $T$ by $D$, and [`gram_transfer`](./LinkControl.lean#L14) compares the weights. Subtraction eliminates the common logarithm in [`link_comm`](./LinkCommutator.lean#L41).

With $A_i=Y_iY_i^*$ and $B_i=Y_i^*Y_i$, [`Probe.row_comm`](./ProbeLinks.lean#L17) gives rapid decay of $\|[\log A_i-\log A_k,N_i]Y_i\|_{\mathrm{HS}}$ for a row pair $i,k$. The identity [`GainMap.dual_jump`](./DualJump.lean#L38) interchanges the two actions under adjunction. For a column pair, [`Probe.col_comm`](./ProbeLinks.lean#L24) then gives rapid decay of $\|[\log B_i-\log B_k,W_i]Y_i^*\|_{\mathrm{HS}}$.

### Transport around one cycle

A [`Wire`](./Intertwiner.lean#L12) from $X$ to $Y$ consists of two polynomially bounded matrix sequences satisfying $LX=YR$. The relation [`Wire.Same`](./Intertwiner.lean#L60) measures their difference on $X$ in Hilbert–Schmidt norm. It is stable under composition on either side. [`rowBridge`](./SampleBridge.lean#L13) and [`colBridge`](./SampleBridge.lean#L30) give the invertible changes of coordinates, using [`row_change_bound`](./LinkInverse.lean#L23) and [`col_change_bound`](./LinkInverse.lean#L34) for the norm bounds.

[`pair_cycle`](./Orbits.lean#L27) and [`hex_cycle`](./Orbits.lean#L33) verify the alternating orders at every root. [`Regulation.Samples.single`](./SingleCycle.lean#L59) identifies one loop operator $B$ for which commutation with $B$ up to rapidly vanishing error is necessary and sufficient for a root action to extend to a [`Compatible`](./Compatible.lean#L15) family. [`Central.extend`](./Central.lean#L16) uses this characterization twice. [`Central.mutual`](./Central.lean#L24) proves mutual commutation for actions commuting with all compatible families.

[`Compatible.probe`](./FamilyProbe.lean#L34) chooses representatives with exact agreement on each row or column while keeping the prescribed root values. The two logarithmic estimates [`Compatible.row_log`](./FamilyLinks.lean#L42) and [`Compatible.col_log`](./FamilyLinks.lean#L50) therefore apply to every compatible family. [`Optimal.log_laws`](./FamilyLinks.lean#L64) derives both [logarithmic commutators](./FamilyLinks.lean#L32) from near-optimality for the discrete objective. The subsequent transport argument uses these two estimates and the single-cycle condition.

### Logarithmic derivatives and compatibility

In the [`SquareFrame`](./SquareFrame.lean#L14) of each invertible block, partition the logarithms of the squared singular values into intervals of width $t$. [`binMask_norm`](./MaskNorm.lean#L27) gives operator norm contraction for matched bins. [`logMask_norm`](./LogMask.lean#L61) bounds multiplication by the log difference on equal and neighboring bins by $9t$. The common entrywise rule [`SquareFrame.cut_map`](./MaskedDirection.lean#L50) preserves the exact identity $LX=YR$ on both sides.

[`transport_moment`](./MixedMoment.lean#L46) controls the discarded entries in terms of the two operator norms and the two Hilbert–Schmidt masses. [`SquareFrame.cut_error`](./MaskedError.lean#L45) supplies the factor $8\exp(-t/2)$ for the squared error. At reciprocal comparison scale this is rapidly decreasing by [`DecayScale.exp_fast`](./ScaleExponential.lean#L18).

[`Wire.derivative_truncate`](./WireDerivative.lean#L55) constructs a polynomially bounded representative of the logarithmic derivative. [`Wire.Same.log`](./WireContinuity.lean#L34) allows equivalent representatives at a vertex. [`Compatible.derivative`](./DerivedFamily.lean#L14) applies the row and column estimates to show that the resulting family is compatible.

### Commutation with the positive square root

For $A=XX^*$, [`log_root_bound`](./LogRootBound.lean#L30) and [`ip_double`](./CommutatorTrace.lean#L13) give the dimension-independent [`root_trace`](./RootTrace.lean#L27) inequality

$$
4\|[A^{1/2},M]\|_{\mathrm{HS}}^2
\le \operatorname{Re}\operatorname{Tr}\bigl(A[[\log A,M],M^*]\bigr).
$$

[`Central.root_left`](./CentralRoots.lean#L32) and [`Central.root_right`](./CentralRoots.lean#L42) apply the compatible derivative to a central action whose adjoint also has a central representative. The opposite directions of a link supply this pair by [`Bridge.source_adj_L`](./BridgeLog.lean#L31) and [`Bridge.source_adj_R`](./BridgeLog.lean#L40). [`Regulation.Samples.row_root`](./LocalRoot.lean#L29) and [`Regulation.Samples.col_root`](./LocalRoot.lean#L48) conclude that the positive square root at each endpoint commutes, up to rapidly vanishing Hilbert–Schmidt error, with the log difference on that link.

### Unitary transport along each link

For positive definite $A,B$ with $rA\le B$ and $rB\le A$, where $0<r\le1$, put $D=\log A-\log B$. Integrating the derivative of the path in [`blendPath`](./BlendPath.lean#L15) gives [`root_exponential`](./BlendEstimate.lean#L28)

$$
\left\|A^{1/2}-e^{D/2}B^{1/2}\right\|_{\mathrm{HS}}
\le \frac{1}{2r^{3/2}}\left\|[A^{1/2},D]\right\|_{\mathrm{HS}}.
$$

The bound on the right is independent of the matrix size. [`LogBound.comm_weighted`](./WeightedStep.lean#L12) controls the error when the exponential passes through an action under a weight. For polar decompositions $X_i=H_iU_i$, the left change of coordinates from $i$ to $k$ is the identity along rows and $U_kU_i^*$ along columns. [`Compatible.unit_col`](./ColumnTransport.lean#L15) verifies the column case. [`UnitTransport.central`](./UnitTransport.lean#L49) transports central actions along arbitrary paths. [`UnitTransport.loop`](./UnitTransport.lean#L53) proves that the action of a closed path is itself central.

### A common weight for the entire cycle

Fix a vertex $o$ and put $H=(X_oX_o^*)^{1/2}$. [`Paired`](./PairedAction.lean#L14) records central representatives of both an action and its adjoint, with estimates under the same weight. [`Paired.transport`](./PairedTransport.lean#L19) preserves this property. The two orientations of a column link require a change of side, verified by [`Wire.polar_same`](./PolarAction.lean#L31). The resulting generators include the logarithmic differences of both types of links and the unitaries around closed paths.

Adjoin the exponentials of the bounded logarithmic differences and take finite sums, scalar multiples and products. [`Generated.adj`](./PathAlgebra.lean#L25), [`Generated.controlled`](./PathAlgebra.lean#L43) and [`Generated.comm`](./PathAlgebra.lean#L63) show that this algebra is closed under adjoints, its elements have polynomially bounded operator norm, and $[H,M]$ and $[M,N]H$ decay rapidly in Hilbert–Schmidt norm. [`RootPath.step`](./RootPath.lean#L24) propagates a product representation along a path from $o$.

Choose a common left unitary $L_i$ on each matched row and a common right unitary $R_i$ on each matched column. [`Hypotheses.path_image`](./PathImage.lean#L40) gives elements $M_i$ of the algebra such that

$$
\|L_i^* X_i R_i-M_i H\|_{\mathrm{HS}}
$$

decays faster than every fixed power of the scale. The discrepancy between the two choices of paths is absorbed into $M_i$ using the central action of a closed path.

### Simultaneous approximation and removal of the perturbations

[`Gauge.score`](./ScoreGauge.lean#L66) proves exact invariance of each finite regulated objective under the matched row and column changes of coordinates. To obtain a common eigenbasis, split the $M_i$ into Hermitian parts and consider a Hermitian member $X$ together with tests $Y$ drawn from $H$ and the products $M_i H$.

In an eigenbasis of $X$, divide the real line into fine bins of width $t>0$ and group $n$ consecutive bins. For the $n$ possible offsets, [`binIndex_split`](./OffsetBins.lean#L53) shows that two eigenvalues less than $t$ apart can be separated at most once. With $P_p$ the pinching for offset $p$, [`cut_sum`](./BinAverage.lean#L48) gives

$$
\sum_{p=0}^{n-1}\|Y-P_p(Y)\|_{\mathrm{HS}}^2
\le \frac n{t^2}\|[X,Y]\|_{\mathrm{HS}}^2+\|Y\|_{\mathrm{HS}}^2.
$$

[`pinching_exists`](./FinitePinching.lean#L13) chooses a common offset for the tests. [`fast_pinching`](./FastPinching.lean#L25) lets the width depend on the commutator errors. Each step rounds one observable to a constant on each group, pinches the weight and the other observables, and preserves earlier exact commutations. [`AlmostFamily.simultaneous`](./RoundAll.lean#L53) iterates this construction and applies [`joint_frame`](./JointBasis.lean#L50) to the commuting approximants.

[`Hypotheses.product_diagonal`](./PathDiagonal.lean#L27) recombines the Hermitian parts. [`Hypotheses.diagonal_limit`](./SampleDiagonal.lean#L29) absorbs the common eigenbasis into both changes of coordinates. The finite-penalty comparisons [`pair_approx`](./FiniteComparison.lean#L19) and [`hexagon_approx`](./FiniteComparison.lean#L23) are auxiliary results. Both parts of Lemma S1 use the continuous regularization below.

### Frequency transport on the approximating sequence

The formalization obtains the link estimates first at the level of logarithms. The estimates below recover the entire interval of frequencies for the same sequence. They allow non-Hermitian operators.

* [`LinkActions`](./LinkActions.lean#L19) states the three operator bounds and the approximate intertwining equation. [`compatible`](./LinkActions.lean#L52) converts these assumptions into the exact pairs used in the cycle argument.
* [`power_diag`](./FrequencyFlow.lean#L38) identifies $A^{it}$ by spectral calculus. [`power_gap`](./FrequencyCommutator.lean#L34) controls the commutator after right multiplication by $A^{1/2}$. The path in [`path_deriv`](./FrequencyPath.lean#L33) interpolates between the exponential of a log difference and the product of the two imaginary powers. [`interval_bound`](./FrequencyBound.lean#L45) estimates the discrepancy independently of the block size.
* [`link_transport`](./FrequencyTransfer.lean#L59) carries the comparison through a weighted action. [`Compatible.row_frequency`](./LinkFrequency.lean#L38) and [`Compatible.col_frequency`](./LinkFrequency.lean#L47) treat the two orientations at every vertex with the appropriate polar change of coordinates.
* [`propagator_eq`](./ModularTransport.lean#L45) gives $P_{ki}(t)=A_k^{it}V_{ki}A_i^{-it}$. [`propagator_unit`](./ModularTransport.lean#L49) and [`propagator_reverse`](./ModularTransport.lean#L57) give unitarity and reversal. [`uniform_transport`](./UniformTransport.lean#L48) quantifies over every link, source vertex and $|t|\le b$ after the same cutoff. [`UniformActions.transport`](./UniformTransport.lean#L26) also allows the actions to range over an arbitrary family satisfying common bounds.

### The continuous regularized objective

The continuous problem has two kinds of integral. [`objective`](./IntegralScore.lean#L19) uses both orders of the Gram penalty with density $t^{-1-1/64}$ and one orientation of each probe. [`Ordering`](./ProbeOrdering.lean#L14) allows the row and column choices to be made independently, including on two parallel links. [`unit_weights`](./ProbeParameters.lean#L49) and [`scales`](./ProbeParameters.lean#L59) give $u^2+v^2=1$ and $u/v=e^{c/2}$. The triangular shear and the positive square root of the correlation matrix appear explicitly in [`row_form`](./ProbeProducts.lean#L32) and [`col_form`](./ProbeProducts.lean#L37). [`product_integral`](./ProbeIntegral.lean#L20) identifies integration against the product measure with the iterated integral weighted by $e^{-|c|}$.

* Each probe is divided by two when treated as a contraction. [`fee_identity`](./ProbeObjective.lean#L41) computes the diagonal term needed to recover its original gain. [`split`](./IntegralScore.lean#L35) includes this term in the cost and identifies the exact error from the penalty on $(0,p^{128}]$. [`penalty_tail`](./PenaltyScore.lean#L67) bounds that error by a constant times $p^{62}$ times the total mass.
* [`exact_integrate`](./KernelAverage.lean#L78) justifies exchanging the variation with the parameter integrals. [`test_identity`](./TestDirection.lean#L47) combines the two-copy variation and a first-order displacement. [`slack_exists`](./TestSlack.lean#L55) gives a common error for all maps and all probe parameters. [`Slack.control`](./TestControl.lean#L23) bounds the squared logarithmic residuals by the resulting nonnegative test.
* [`Maximizing.adaptive`](./IntegralMaximizers.lean#L26) selects a cutoff that accounts for both the objective gap and the intertwining error. [`truncations`](./IntegralMaximizers.lean#L61) checks the hypotheses of [`test_fast`](./TestOptimal.lean#L46), including the growth of the truncated measure. [`shares`](./AverageBounds.lean#L32) bounds each individual contribution by the total divided by $\epsilon$.

### Integral probes and transport after repair

[`Repair`](./RepairComparison.lean#L24) records near-optimality of the initial unit tuple and rapid decay of the distance to the repaired blocks. [`average_change`](./IntegralChange.lean#L19) controls the displacement under integration. [`Repair.value_change`](./RepairComparison.lean#L59) balances it against the growing mass of the truncated penalty. [`Repair.maximizing`](./RepairOptimal.lean#L21) therefore obtains near-optimality of the repaired tuple for the continuous objective.

* **Lemma S4.** [`prescribed`](./FixedActions.lean#L20) preserves all the specified left actions at once. [`defect`](./ProbeResidual.lean#L65) is the matrix $[\log((SY)(SY)^*),\widehat N]SY-S\Omega D$ with $D_e=N_eY_e$. The scalar log shift cancels in the commutator, so [`row_square`](./ProbeSquare.lean#L31) and [`col_square`](./ProbeSquare.lean#L39) give the factor four in the squared error. [`finite_row`](./DefectIntegrable.lean#L51) and [`finite_col`](./DefectIntegrable.lean#L57) prove absolute integrability at each finite stage. [`Repair.probe`](./RepairOptimal.lean#L41) gives rapid decay for each chosen orientation. [`Repair.uniform_probe`](./RepairOptimal.lean#L52) allows the actions and their index set to vary with the stage.
* **Lemma S5.** The derivative estimates for both orientations are obtained from these same probe integrals. The proofs of [`Maximizing.fourier_transport`](./FourierTransport.lean#L23) and [`Repair.uniform_transport`](./RepairOptimal.lean#L58) use a cutoff Fourier transform. The single-cycle hypothesis enters the subsequent loop argument. The independent penalty estimate [`Maximizing.logs`](./IntegralLogLaws.lean#L21) is separate from this proof.

### Section S3. Phase variations for the integral objective

The full ordered penalty is the sum of [`link`](./PairIntegral.lean#L22) over the two matchings by [`penalty_link`](./LinkTotal.lean#L29). [`gradient`](./PenaltyGradient.lean#L19) is equation (T) with the half-line above one written using the reciprocal variable. Its integrability follows from [`step_norm`](./StepBound.lean#L26). This representation keeps both orientations of every link, including parallel links.

* [`uniform_curve`](./LinkIntegralVariation.lean#L28) bounds the symmetric difference from below throughout a compact interval of phase shifts. [`lower_on_interval`](./CurveInterval.lean#L23) and [`lower_integral`](./IntegralCurve.lean#L37) pass the resolvent estimate to [`link_variation`](./LinkIntegralVariation.lean#L60). [`band_variation`](./BandVariation.lean#L35) gives the two positive terms and the negative commutator term in the band inequality.
* [`row_lower`](./ShearGram.lean#L82), [`col_lower`](./ShearGram.lean#L86), [`adj_row_lower`](./ShearGram.lean#L92) and [`adj_col_lower`](./ShearGram.lean#L99) verify the Gram lower bounds in both directions. Convexity gives the finite-increment estimate [`full_mean`](./SupportedIncrement.lean#L46). It applies also at singular blocks. [`Flat.pair`](./ProbeMean.lean#L85) and [`Flat.adj_pair`](./ProbeMean.lean#L91) integrate the two-sign inequalities including the diagonal charges.
* [`Attains`](./FixedMaximum.lean#L23) expresses the homogeneous fixed-size maximum. [`budget_exists`](./FixedMaximum.lean#L43) chooses a bound independent of the block size from an upper bound on the maximum. [`Attains.pressure`](./FixedMaximum.lean#L58) controls both matchings. [`Pressure.phase`](./LinkPressure.lean#L41) applies that bound to Hermitian phase directions at an invertible tuple.

### Section S3. Fixed-size extrema and common kernels

[`objective_cont`](./IntegralContinuity.lean#L86) and [`objective_scale`](./ContinuousScaleLaw.lean#L80) give continuity and homogeneity for the integral objective. [`attain_unit`](./ContinuousMaximum.lean#L33) chooses a maximizing tuple on the unit sphere.

* [`ker_coefficient`](./KernelCoefficient.lean#L78) evaluates the coefficient of `s log s` for every positive semidefinite perturbation. At a perturbation of the block by `±tW`, take `s = t²`. The proof sandwiches the increment using the logarithm at a positive shift. [`ker_pair_eq`](./KernelProjection.lean#L66) identifies when the coefficient equals the entire squared Hilbert–Schmidt norm.
* [`link_window`](./LinkWindow.lean#L33) keeps the interval from one half to one, giving a uniform lower bound by monotonicity. [`kernel_link`](./KernelLink.lean#L21) compares the logarithmic coefficient with the quadratic loss allowed by maximality. [`Pressure.row_null`](./KernelEquality.lean#L55) uses a polar unitary to vary in any Hermitian direction supported in the left kernel, including each rank-one projection. [`Attains.kernels`](./KernelRanks.lean#L40) obtains both kernel equalities.
* [`SharedKernels.ranks`](./KernelRanks.lean#L47) propagates the common size around the alternating cycle. [`active_iso`](./ActiveSpace.lean#L41) and [`select_active`](./KernelRanks.lean#L62) select an isometry at each row and each column. [`Aligned.objective_eq`](./SpreadObjective.lean#L69) checks all terms of the objective under the matched embeddings. [`Attains.remove_kernels`](./KernelReduction.lean#L40) and [`invertible_max`](./ContinuousMaximum.lean#L41) preserve maximality, the objective value and unit mass.

### Section S3. Uniform bounds and the resolvent formula

* [`pinch_entropy`](./ProbePinching.lean#L53) controls the entropy change of the two-copy pinching using the diagonal sign flip. [`row_gain_bound`](./ProbeMagnitude.lean#L27) and [`col_gain_bound`](./ProbeMagnitude.lean#L52) use opposite Grams to keep the probe estimate independent of block size. [`objective_close`](./RegulationSize.lean#L53) bounds the total regularization error. [`approximate_max`](./IntegralSupremum.lean#L76) gives invertible exact fixed-size maximizers within `exp(−M)` of the supremum over all block sizes.
* [`half_line`](./GradientWeight.lean#L53) unfolds the two contributions at reciprocal scales. [`gradient_half_line`](./UnfoldGradient.lean#L17) gives equation `T` on the entire positive half-line. [`green_integral`](./GreenHalfLine.lean#L18) substitutes `z = 1/s − 1` in the logarithm difference. [`green_fubini`](./GreenFubini.lean#L51) establishes integrability on the quadrant and interchanges its two integrations.
* [`parallel_integrable`](./ParallelIntegral.lean#L49) constructs the middle operator in `resM` by parallel sums. [`core_mono`](./ResolventCore.lean#L37) and [`core_growth`](./ResolventCore.lean#L44) give the two order estimates. [`gradient_resolvent`](./GradientResolvent.lean#L36) proves the integral identity against every positive test matrix, and [`local_kernel_bound`](./GradientResolvent.lean#L57) retains only the interval from a scale to twice that scale.

### Section S3. From narrow bands to the operator bound

[`partition_bands`](./DisjointBands.lean#L38) groups the spectrum in disjoint intervals with successive endpoints in ratio `5/4`. [`compressed_kernel`](./CoreCompression.lean#L16) tests the compression of the middle operator on each of its positive eigenvectors, using the local resolvent bound. [`core_compressed_le`](./CoreCompression.lean#L48) uses the coarser resolvent lower bound `1/(4λ)`. [`kernel_profile`](./KernelProfile.lean#L52) gives the two regimes of the diagonal bound for the full kernel.

[`block_quadratic`](./SchurQuadratic.lean#L36) takes the square root of the positive kernel, so that expanding the squared norm bound gives the geometric means of the diagonal estimates. [`profile_mass`](./SchurMass.lean#L35) integrates these products. For `λ ≤ μ` the decaying majorant for the smaller scale is integrable all the way down to zero, so one bound covers both intervals below `μ`. [`decay_mass`](./SchurSeries.lean#L34) gives the exponent `1/128`. [`decay_row`](./SchurSeries.lean#L50) and [`schur_scalar`](./SchurTest.lean#L21) control the symmetric matrix by its geometric row sums. [`gradient_bound`](./GradientBound.lean#L25) is equation `Tbound`.

### Section S3. Exponential tail and simultaneous repair

[`tau_bound`](./GradientSlab.lean#L51) tests `T` between `1/R` and `2/R`. [`green_eigen_lower`](./PositiveDirection.lean#L41) and [`log_eigen_lower`](./LogarithmicSlope.lean#L20) use the resolvent on the positive eigendirections of `E/R − D`. [`trace_log_lower`](./LogarithmicSlope.lean#L33) sums by Cauchy–Schwarz and keeps the denominator in multiplicative form, including when the positive part vanishes.

[`active_exact`](./PositiveSupport.lean#L48) and [`minorant`](./PositiveSupport.lean#L54) give the maximizing projection formula. [`trace_lipschitz`](./TraceEnvelope.lean#L21), [`tau_ac`](./TraceEnvelope.lean#L34) and [`tau_derivative`](./TraceEnvelope.lean#L43) justify differentiation with the projection fixed. [`integrate_slope`](./TailIntegration.lean#L28) integrates the inequality with an exponential factor, which also works where the trace is zero. [`exponential_tail`](./ExponentialTail.lean#L43) gives equation `tail`. [`Attains.tails`](./MaximizerTail.lean#L40) applies its normalized version to both orientations of every link.

[`admissible_exists`](./AdmissibleScale.lean#L27) synchronizes `R = M²` with the two exponential remainders. [`repair_contraction`](./RepairTraceNorm.lean#L33) gives the factor `2/R` for the sum of trace norms. [`repair_trace`](./TotalRepair.lean#L15) uses the positive fixed-point iteration and counts row and column terms separately, including parallel links. [`lift_total`](./TotalLift.lean#L15) uses the original polar unitaries and the square-root bound. [`samples_from_maxima`](./RepairedSequence.lean#L47) supplies the sequence of exact continuous maximizers and the comparable tuples required by Section S4.

### Section S5. The scalar Fourier multipliers

The convention in [`transform`](./FourierBeta.lean#L16) uses angular frequency. [`sigmoid_substitution`](./LogisticFactors.lean#L55) applies the change of variables `y ↦ exp(y)/(1+exp(y))`. This combines the exponential substitution with the map from the positive half-line to the unit interval. [`shift_convolution`](./KernelConvolution.lean#L38) and [`psi_convolution`](./KernelConvolution.lean#L61) derive the two scalar convolution identities. [`shift_first`](./LogisticDerivative.lean#L36) differentiates under the integral and integrates by parts. [`first_second`](./LogisticDerivative.lean#L74) gives the convolution of two logistic densities.

[`transform_beta`](./FourierBeta.lean#L58) computes the two elementary transforms by Euler’s beta integral. [`transform_bell`](./EulerMultipliers.lean#L13) and [`transform_logistic`](./EulerMultipliers.lean#L26) apply the reflection formula, including the value at zero. [`transform_product`](./TransformProduct.lean#L26) proves the convolution rule by Fubini. [`psi_transform`](./FourierMultipliers.lean#L19) and [`second_transform`](./FourierMultipliers.lean#L24) are the two identities in `mult`. [`multipliers_lower`](./FourierMultipliers.lean#L48) gives a joint lower bound on every compact frequency interval. [`psi_decay`](./KernelRegularity.lean#L53) and [`second_decay`](./KernelRegularity.lean#L57) supply the exponential majorants for cutoff removal.

### Section S5. Differentiation at the two-label probe

[`gram_path`](./ProbeGramPath.lean#L75) expands the Gram matrix in the parameter `r`. [`Controlled.gram`](./GramControl.lean#L21) bounds the two coefficients relative to the Gram matrix at zero. [`RelativeOrder`](./RelativeOrder.lean#L16) writes the normalized operator-norm bound as two inequalities in the positive semidefinite order. [`log_difference`](./LogDifferential.lean#L45) and [`resolvent_expansion`](./ResolventExpansion.lean#L17) yield [`differential_norm`](./LogRemainder.lean#L17) and [`log_remainder`](./LogRemainder.lean#L25) without a lower bound on the spectrum in the constants. [`twist_taylor`](./ShearTaylor.lean#L53) controls conjugation by the row shear. [`test_taylor`](./TestTaylor.lean#L36) applies both estimates to the actual probes.

[`entry_formula`](./BlockDerivative.lean#L24) evaluates a mixed matrix entry by a continuous divided difference. [`scaled_gap`](./LinkMultiplier.lean#L81) computes the translated log gap. [`row_derivative`](./RowDerivative.lean#L17) includes the shear correction in the upper right entry. [`col_factor_entry`](./PolarEntry.lean#L25) and [`col_derivative`](./ColumnDerivative.lean#L17) give the column kernel. [`derivatives`](./DerivativeTable.lean#L27) proves the right derivatives at zero in both orientations, and [`lower_adjoint`](./DerivativeTable.lean#L43) puts the lower block in the adjoint convention of `derivatives`. [`derivative_error`](./DerivativeTable.lean#L35) gives the uniform quadratic estimate for the same kernels.

### Section S5. From the integrated probes to the derivative commutators

[`reduce_row`](./ReducedResidual.lean#L37) cancels the shear on the left, using equality of the two row actions. [`reduce_col`](./ReducedResidual.lean#L55) factors out the positive square root on the right. [`right_root_hs`](./RemoveShear.lean#L17) controls the inverse action directly by the lower Gram bound. [`tile_reduced`](./ResidualTiles.lean#L19) extracts the two corners of the transformed residual. The diagonal term containing `Ω` drops out in each corner. The calculation allows non-self-adjoint actions.

[`window_control`](./ProbeWindow.lean#L42) and [`gain_lower`](./ProbeWindow.lean#L31) bound the coefficients and inverse gains on `|c| ≤ L`. [`averaged_point`](./MixingPoint.lean#L37) combines the derivative remainder with [`weighted_tile`](./WeightedResidual.lean#L40). [`rect_square`](./WindowSquare.lean#L25) integrates on `[-L,L] × [δ,2δ]`. Applying [`window_cs`](./WindowCS.lean#L16) gives [`window_average`](./MixingAverage.lean#L33) with the factor `√((δ⁻¹)³)`. The exponents in [`choose_step`](./WindowPowers.lean#L37) and [`fast_average`](./FastAverage.lean#L15) are chosen after the window and the desired error order have been fixed.

[`probe_integrals`](./ChosenProbes.lean#L55) takes the row or column integral from Lemma S4 for the orientation in the objective. [`picked_comm`](./SmallCommutator.lean#L29) uses either off-diagonal block and [`window_orient`](./ChosenProbes.lean#L40) reflects the shift for the lower block. [`smallcomm`](./SmallCommutator.lean#L64) is the resulting rapid decay in `smallcomm` on every window of width `B log M` for positive integral `B`. Such widths are cofinal among the fixed positive multiples of `log M`.

### Section S5. Fourier transport and uniform estimates

[`chi`](./SmoothWindow.lean#L14) subtracts two translates of a fixed smooth transition. [`uniform_wave`](./WindowWaveBound.lean#L29) bounds the second derivative of the cutoff wave uniformly for bounded frequencies. [`fourierWeight`](./FourierWeights.lean#L21) chooses this derivative on rows and the wave itself on columns. [`test_parts`](./CutoffParts.lean#L32) integrates by parts twice on rows. [`cutoff_move`](./TranslatedFlow.lean#L49) applies the resulting identity in the two eigenbases. [`cutoff_bound`](./CutoffCommutator.lean#L32) bounds the truncated commutator by the derivative integral.

[`weightedV`](./LinkComparison.lean#L45) controls both signs of the half powers. [`cell_balance`](./MixedMoments.lean#L32) identifies the inverse ratio moment, and [`ratio_moment`](./RatioMoments.lean#L14) bounds the exponential of the absolute log gap. [`weighted_shift_sq`](./MixedMoments.lean#L42) sums over the mixed spectral coordinates. [`weighted_bracket`](./WeightedShift.lean#L64) handles the two actions, with the source action conjugated by the source square root. [`lostWeight_bound`](./WindowTails.lean#L21) and [`discarded_bound`](./FourierTransfer.lean#L18) control the lost integral by a multiple of `exp((1−L)/4)`. [`moderate_tail`](./LinkTailCost.lean#L30) bounds its coefficient independently of the window.

[`uncut_identity`](./UncutFlow.lean#L35) identifies the full Fourier integral with the multiplier times the propagator. [`transfer_bound`](./FourierTransfer.lean#L48) combines it with the truncated estimate. [`remove_windows`](./CutoffOrder.lean#L28) chooses a width for each desired power of the comparison scale. [`Maximizing.fourier_transport`](./FourierTransport.lean#L23) then uses the common lower bound on the scalar transforms. [`Maximizing.fourier_uniform`](./FourierTransport.lean#L42) proves simultaneous uniformity over actions and frequencies by arbitrary selections at successive stages.

[`Bounds`](./ProbeStage.lean#L38) and [`Conclusions`](./ProbeStage.lean#L64) state the hypotheses and joint estimates for a single finite-dimensional instance. [`bracket_exists`](./ContinuousScale.lean#L28) puts a comparison scale between `M⁻³` and `M⁻²`. [`uniform_estimates`](./StageBounds.lean#L34) transfers both lemmas to all sufficiently large real `M` with a common accuracy requirement for all dimensions.

### Section S6. Transport on a path and the two uses of the cycle

[`FrequencyPath`](./LinkPaths.lean#L27) records a path of a fixed length. Every edge has its own bounded sequence of real frequencies. [`reverse`](./LinkPaths.lean#L43) and [`shift`](./LinkPaths.lean#L56) reverse a path and shift all frequencies by a common amount. [`FrequencyPath.pathest`](./PathNorms.lean#L36) proves both operator norm estimates by multiplying the relative factors.

[`Compatible.representatives`](./ActionRepresentatives.lean#L32) selects the row and column actions, preserving the chosen source action exactly. [`step_action`](./PathTransport.lean#L18) invokes the Fourier transport lemma. [`FrequencyPath.transport`](./PathTransport.lean#L41) composes these weighted identities and [`FrequencyPath.action`](./PathTransport.lean#L57) gives the estimate on a path. [`FrequencyPath.loopcomm`](./FrequencyLoops.lean#L19) uses the single closing equation first with its own matrix and then with the first loop as the action. This works at any root and for independently varying bounded frequencies. [`FrequencyPath.shifted_inverse`](./FrequencyLoops.lean#L29) supplies the second loop used in the trace argument.

### Section S6. Commutation with the square root

[`loop_formula`](./LoopTrace.lean#L51) expands the trace of the commutator with the reversed and shifted loop. [`FrequencyPath.trace_fast`](./LoopBounds.lean#L19) applies the two-loop result and the complex Cauchy–Schwarz inequality. [`deriv_series`](./LoopSeries.lean#L20) differentiates the finite spectral sum. [`weighted_log_sq`](./LogSquare.lean#L30) and [`second_weight`](./LoopCurvature.lean#L22) bound the second derivative by two inverse moments. [`FrequencyPath.cross_term`](./LoopBounds.lean#L30) controls each moment by the path estimate, independently of the shift.

[`taylor_step`](./TaylorStep.lean#L11) bounds the first derivative using a positive step and the curvature bound. [`first_sign`](./LoopSign.lean#L20) gives its signed spectral expansion, and [`first_lower`](./LoopSign.lean#L32) bounds four times the square of the Hilbert–Schmidt commutator by its norm. [`FrequencyPath.commroot`](./LoopRoot.lean#L23) applies these estimates with every even inverse power of `M` as step size.

### Section S6. Local bases and the truncated log gap

[`cut_tree`](./CutCycle.lean#L66) constructs the zero-frequency paths for the pair and the hexagon. [`cut_factor`](./TreeGauge.lean#L59) makes the polar unitaries equal to the identity on all but the omitted bipartite edge. [`factor`](./TreeGauge.lean#L69) gives the transformed matrices. [`closing_path`](./TreeGauge.lean#L34) realizes the remaining unitary by the zero-frequency cycle. [`mixed_path`](./GlobalComm.lean#L22) follows a path at the common frequency and returns at zero frequency. [`globalcomm`](./GlobalComm.lean#L51) applies square-root commutation to both kinds of loop at every vertex. [`globalcomp`](./GlobalComparison.lean#L35) gives both Gram comparisons with a common exponent.

[`flow_diag`](./TreeSpectral.lean#L37) identifies the eigenvalues in the chosen coordinates. [`integral_oscillation`](./Oscillation.lean#L25) evaluates the exact integral on `[−1,1]` in terms of the sinc function. [`truncated_gap`](./TruncatedGap.lean#L46) proves the lower bound with constant `1/6`. [`integrated_gap`](./LogEnergy.lean#L44) sums this estimate over the spectral coordinates. [`logbins`](./LogBins.lean#L23) passes from arbitrary frequency selections to one rapid majorant for the integral.

### Section S6. Trace norm commutation and one translation for all blocks

[`factor_gap`](./RelativeGap.lean#L20) factors the commutator as the sum of the left and right actions of the root on a single relative gap matrix. [`gap_hs`](./RelativeGap.lean#L32) and [`traceNorm_product`](./TracePair.lean#L14) give [`tracecomm`](./TraceCommutation.lean#L22). [`logEnergy_left`](./WeightedGap.lean#L34) and [`logEnergy_right`](./WeightedGap.lean#L23) treat the two tests obtained by multiplying the closing unitary by the base root on either side.

[`floorShift_mean`](./GridMean.lean#L44) integrates the translated floor function. [`grid_probability`](./GridSplit.lean#L64) proves the exact separation probability for an offset uniform in the half-open unit interval, scaled by the grid width. [`grid_expectation`](./GridCut.lean#L47) gives the expected squared Hilbert–Schmidt loss. [`grid_log_bound`](./GridSelect.lean#L17) and [`grid_comm_bound`](./GridSelect.lean#L30) apply Cauchy–Schwarz to the two kinds of estimates used for successive partitions. [`grid_select`](./GridSelect.lean#L43) selects a common offset by summing all losses before taking the mean. [`translation`](./RootTranslation.lean#L60) uses the mesh `1/M` with all roots and both unitary tests.

### Section S6. The weighted trace

[`rootGrid_order`](./RootGrid.lean#L36) and [`partition_square`](./PartitionOrder.lean#L34) compare the lower-endpoint weight with the original root. [`cut_square`](./PinchOrder.lean#L49) proves the compressed square inequality. [`right`](./SquareComparison.lean#L39) and [`left`](./SquareComparison.lean#L53) transfer errors to the other roots. [`scaled_norm`](./PinchInverse.lean#L57) controls the operator norm after division by the weight. [`compressed`](./CompressedCycle.lean#L21) collects the bounds for this partition.

[`weighted_cyclic`](./WeightedTrace.lean#L18) proves cyclicity for matrices commuting with the weight. [`weighted_one_trace`](./WeightedAbsolute.lean#L22) identifies the weighted trace of the modulus, and [`weighted_interpolation`](./WeightedTrace.lean#L59) controls the squared weighted two-norm. [`scaled_comm`](./WeightedInterpolation.lean#L22) cancels the two inverse factors in the first commutator. [`trace_transfer`](./TraceTransfer.lean#L28) controls the change under pinching. [`ZV`](./LogPartition.lean#L63) treats the mixed commutator. [`defect_identity`](./PinchDefect.lean#L17) and [`adjoint_defect`](./PinchDefect.lean#L34) are exact identities from orthogonality of the retained and discarded entries. [`normal`](./PartitionCommutators.lean#L46) uses them to control the commutator with the adjoint. [`family`](./CentralFamily.lean#L42) assembles the scaled roots with the real and imaginary parts of the compressed polar unitary.

### Section S6. Successive refinements and the final change of basis

[`refine_grid`](./RefineGrid.lean#L30) chooses an offset inside the existing blocks. [`step`](./Midpoints.lean#L32) keeps earlier rounded matrices fixed and compresses the remaining family. [`successive`](./Successive.lean#L31) iterates this over the finite list of observables. [`joint`](./Successive.lean#L56) diagonalizes the resulting commuting family with the original weight. Given a common polynomial degree `d`, [`CentralFamily.common_basis`](./CommonBasis.lean#L37) takes the mesh of degree `d + 3`. [`product_limit`](./MeshProduct.lean#L41) accounts for the loss of a polynomial factor on products. [`assemble_product`](./AssemblePolar.lean#L39) recombines the real and imaginary parts. [`diagonal_edges`](./DiagonalEdges.lean#L21) uses the extra factor on the closing edge alone. [`diagonal_gauge`](./DiagonalGauge.lean#L20) absorbs the common basis into the row and column unitaries.

### Section S6. Equality of the two regularized values

[`direct_objective`](./ObjectiveDirect.lean#L19) decomposes a diagonal tuple into scalar objectives, including zero entries. [`direct_penalty`](./PenaltyDirect.lean#L47) and [`direct_pair`](./ProbeDirect.lean#L36) exchange finite sums with the integrals. [`direct_upper`](./ObjectiveDirect.lean#L42) applies the scalar maximum to each entry by homogeneity. [`change_estimate`](./ObjectiveModulus.lean#L32) and [`objective_convergence`](./ObjectiveLimit.lean#L39) control the objective on varying matrix sizes using a fixed cutoff followed by a vanishing cutoff. [`Repair.changed`](./RepairLimits.lean#L33) transfers the two limits from the original maximizers through the repair and matched coordinate changes. [`Repair.le_scalar`](./ContinuousScalar.lean#L19) takes the limit of the diagonal upper bounds. [`best_eq_fixed`](./ContinuousScalar.lean#L32) combines this with the inclusion of size one in the supremum.

### Sections S3 and S6. Uniform approximation and removal of both parameters

[`OrthogonalMap.flag_inner_combine`](./FlagOverlap.lean#L49) computes the overlap with the common-flag embedding. [`OrthogonalMap.flag_distance`](./FlagDistance.lean#L40) gives the distance bound $\sqrt{2a}$. [`OrthogonalMap.flag_uniform`](./FlagUniform.lean#L40) compares conditional entropies with the same untouched marginal. Lean-QIT's conditional entropy continuity theorem uses the common-state binary mixture and gives a modulus in the fixed flagged output dimension. [`full_error`](./UniformRegulation.lean#L39) includes the two continuous regularizers, the zero tuple and the homogeneous mass factor.

[`delta`](./UniformDelta.lean#L22) is the supremum over unit tuples of every finite square size. [`delta_bounds`](./UniformDelta.lean#L38) and [`totalError_limit`](./UniformRegulation.lean#L21) control it jointly as both parameters tend to zero. [`scalar_error`](./ScalarError.lean#L37) applies this bound at the given tuple and at the size-one maximum. [`remove_regulation`](./RemoveRegulation.lean#L20) takes the joint limit. [`rectangular`](./RemoveRegulation.lean#L43) pads arbitrary rectangular blocks. [`two_block`](./CycleClosure.lean#L11) and [`six_block`](./CycleClosure.lean#L18) supply the two choices of coefficient map, cost and cycle from Lemma S1.

## Classification of supports of upper rank at most two

| Unconditional result | Lean declaration |
| --- | --- |
| Equations from the coefficients of a bordered three by three minor | [`border_equations`](./RankMinor.lean#L14), [`Pivot.has_chart`](./RankChart.lean#L11) |
| The branch with a common row and column | [`Chart.separated_cross`](./RankLine.lean#L50) |
| The alternating factorization in the other nondegenerate branch | [`Chart.alternating_of_mixed`](./RankAlternating.lean#L31) |
| Algebraic classification, including proper common ranges and nontrivial common kernels | [`classify_support`](./Classification.lean#L59) |
| Common right change of coordinates for full column factors | [`thin_factor`](./ThinFactor.lean#L34), [`common_factor`](./CommonFactor.lean#L28) |
| Classification with local isometries and a positive diagonal scaling | [`local_classification`](./LocalClassification.lean#L47) |
| Preservation of formation entropy and of the pure-state inequality under local isometries | [`EF_local`](./LocalLift.lean#L43), [`pureBound_local`](./LocalLift.lean#L74) |
| Inclusion in the isometric image of the normalized edge frame | [`skew_coordinates`](./SkewFrame.lean#L23), [`scaled_support`](./SkewTransfer.lean#L39) |

[`upper_two_of_cases`](./UpperReduction.lean#L66) reduces the pure-state form of Theorem 1B to [`OneSmallPure`](./UpperReduction.lean#L9) for a local dimension at most two, [`CrossPure`](./UpperReduction.lean#L15) for support on one row and one column, and [`SixBlockEstimate`](./SixReduction.lean#L13) for the scaled alternating space.

### Lemma S2 with full local supports

[`support_classification`](./ExactClassification.lean#L72) gives the precise alternative for the support of a state. In the first case [`UnitaryCross`](./UnitaryCross.lean#L31) puts every vector on the same row and column by two local unitaries. In the second case [`FullScaledSkew`](./ExactClassification.lean#L16) asserts that both dimensions equal three and that the space equals $\Lambda\mathcal A_3$ in unitary coordinates. [`proper_image_cross`](./ProperAlternating.lean#L68) proves that every proper subspace of the alternating space falls into the first case. [`reduced_classification`](./ExactClassification.lean#L56) also applies directly to a subspace.

## The row and column case

[`cross_of_six`](./CrossReduction.lean#L45) proves `CrossPure` from the same six-entry inequality. [`tag`](./StarTag.lean#L30) coherently separates each distinguished direction from its orthogonal complement. [`encode_cross`](./CrossLabel.lean#L52) places the three possible pairs of labels on the support of [`corner`](./CornerFrame.lean#L14), with a product vector on each occupied pair. This allows a zero coefficient on any of the three pairs.

For the first marginal, [`fixed_marginal`](./FixedMarginal.lean#L37) gives a pure decomposition preserving the three probabilities. [`ent_corner`](./CornerProduct.lean#L75) evaluates its costs by local isometries. For the second marginal, [`register_retained`](./BlockRegister.lean#L53) bounds the cost after local discards. [`corner_pure`](./CornerRoof.lean#L32) combines the two bounds using the three-entry specialization [`corner_bound`](./CornerFrame.lean#L43).

[`cross_pure`](./RankConsequences.lean#L57) concludes this case unconditionally. The six-cycle estimate also supplies [`six_bound`](./RankConsequences.lean#L55).

## When one local dimension is at most two

[`upper_two_of_compression`](./SmallReduction.lean#L76) reduces Theorem 1B to [`TwoRowCompression`](./SmallReduction.lean#L12) and `SixBlockEstimate`. For a normalized array of two rows of blocks, the first hypothesis bounds the entropy of the full array from below by the entropy of the matrix of block Hilbert–Schmidt norms plus the mean entropy within blocks.

The reduction to two rows uses an exact finite-dimensional alignment. Given rectangular amplitudes $A,B$, [`polar_right`](./Polar.lean#L18) chooses a unitary $W$ so that $A^*BW$ is positive semidefinite. Put $C=BW$ and $R=A+C$. [`gram_effect`](./GramEffect.lean#L25) constructs a positive contraction $D$ with $DR=C$, including singular Gram matrices. Measuring in eigenbases of $D$ and $W$ gives [`two_row_alignment`](./RowAlignment.lean#L41).

For the first marginal, [`EF_phase_bound`](./PhaseEnsemble.lean#L30) applies concavity of entropy after a local phase correction depending on the measurement outcome. [`aligned_roof`](./AlignedRoof.lean#L20) computes the averaged qubit state. In [`two_row_basis`](./SmallReduction.lean#L20) only the basis on the first pair changes in the full array. The measurement on the other pair is used solely to exhibit a decomposition of the first marginal. [`small_of_compression`](./SmallReduction.lean#L70) also covers smaller dimensions and the other ordering of the parties.

### Rigidity along a reflected line

[`line_equality`](./PencilRigidity.lean#L75) concerns two Hermitian pencils $A+zB$ and $C+zD$ with $C,D$ positive semidefinite. The conditions [`Touch`](./RealContact.lean#L50) are imposed in both directions. They require identical quadratic traces and a real quadratic majorant for the difference of entropy sums, with contact at the base matrix. The theorem proves equality for every real $z$.

* [`trace_poly`](./PolynomialSpectrum.lean#L72) identifies polynomial sums over the roots of the characteristic polynomial. [`sum_limit`](./SpectrumLimit.lean#L35) and [`diff_sum`](./SpectralAnalytic.lean#L52) prove continuity and holomorphic dependence under scalar hypotheses on a neighborhood of the spectrum. Eigenvalues are counted with multiplicity.
* [`liftTrace_support`](./SpectralMinorant.lean#L29) constructs a local holomorphic minorant of a regularization of the spectral sum. [`max_boundary_limit`](./LiftMaximum.lean#L61) removes the regularization by compactness. [`pencil_max`](./PencilMaximum.lean#L67) applies this comparison to the two pencils in the upper half-plane.
* [`cluster`](./ZeroCluster.lean#L58) bounds the small eigenvalues by a constant times the size of the perturbation. [`trace_model`](./TraceModel.lean#L88) gives the two expansions with a logarithmic remainder. [`Touch.slope`](./RealContact.lean#L67) recovers the linear coefficient from the real inequality.
* [`half_plane_equality`](./BoundaryEquality.lean#L46) compares with a Poisson kernel outside a small disk at any proposed point of strict inequality. The logarithmic barrier controls the outer semicircle. The estimate along the positive imaginary axis then rules out strict inequality.

This entropy argument is used for the reflection step in the two-column problem. The underlying reflection construction is described in [Vuong, §5](https://zenodo.org/records/25179211).

### Reduction to two scalar columns with an auxiliary matrix

[`binary_bound`](./BinaryBound.lean#L14) transfers any [`ScalarBound`](./ScalarGrid.lean#L18) to four rectangular blocks $X_{ij}$ and an arbitrary positive semidefinite matrix $V$ on the row space. For $g(A)=\operatorname{Tr}(A\log A)$ the objective is
$$g(XX^*+V)-g(V)-\sum_{i,j}g(X_{ij}X_{ij}^*).$$
The linear upper bound charges the four squared Hilbert–Schmidt norms and the traces of the two diagonal blocks of $V$. The coefficients can have either sign. This is the scalar testing step of [Adesso and Fang, Appendix C](https://arxiv.org/abs/2612.26557).

* [`positive_peak`](./BinaryPeak.lean#L72) obtains a normalized maximizer at a fixed square block size if a violation exists. [`aligned_peak`](./BinaryPolar.lean#L81) arranges for the four polar factors to be diagonal and the auxiliary amplitude to be positive semidefinite.
* [`common_equality`](./CommonPencil.lean#L78) applies the rigidity theorem to Hermitian dilations. [`optimal_add`](./PositiveParts.lean#L64) proves that maximizers with common polar factors can be added. Positivity prevents cancellation to zero.
* [`pinch`](./OptimalPinch.lean#L14) adds conjugates by coordinate sign changes. After all coordinates have been treated, [`positive_diagonal`](./OptimalPinch.lean#L39) and [`ScalarBound.assembled`](./ScalarGrid.lean#L67) reduce the objective to a sum of scalar objectives. [`scalar_square`](./ScalarDominates.lean#L29) inserts the square root of $V$. Isometric embeddings preserve the charges and entropy terms for rectangular blocks.

### Scalar curvature with a prescribed auxiliary diagonal

The real coordinates in [`Q`](./BlochPlane.lean#L12) are the trace, twice the off-diagonal entry, and the difference of diagonal entries. We keep the two diagonal entries of the auxiliary matrix as variables and optimize only over its off-diagonal entry. The input matrix is the sum of two real column Grams and $\delta I$ with $\delta>0$.

* Write $a>b>0$ for the eigenvalues and $L=(a-b)/(\log a-\log b)$. [`correction_mono`](./MeanSlope.lean#L54) proves that $(L^2-ab)/(a+b-2L)$ is increasing in each eigenvalue. The proof factors the derivative and uses [`rem_nonneg`](./MeanRemainder.lean#L79). The fourth derivative of the remainder is $e^t(t^2+4t-2+2e^{-2t})\geq 0$, and its first four Taylor coefficients vanish.
* This yields [`omega_difference`](./QubitComparison.lean#L62) when the two matrix logarithms have the same off-diagonal entry. [`response_bound`](./LogResponse.lean#L46) gives the dual quadratic bound. [`column_bound`](./ColumnSquares.lean#L51) completes squares for a single column. Adding the two columns gives [`hessian_bound`](./TableHessian.lean#L30).
* [`Moves.grad`](./LogGradient.lean#L52) and [`velocity_moves`](./ColumnDerivatives.lean#L44) compute the derivatives of the logarithm and square-root amplitudes. [`Path.variation`](./StationaryPath.lean#L34) and [`Path.curvature`](./StationaryPath.lean#L43) give the first variation and the curvature bound along affine changes of the six masses. [`slope_le`](./MonotoneSlope.lean#L59) permits singular increments, and [`slope_strict`](./AuxiliarySlope.lean#L32) gives strict decrease at a stationary point for a positive definite increment.

### Concavity, separation and the two-column inequality

[`optimum`](./ScalarEnvelope.lean#L9) fixes the two auxiliary diagonal entries and maximizes the trace difference on the closed interval of feasible nonnegative off-diagonal entries. [`cont_envelope`](./ScalarEnvelope.lean#L31) proves continuity after rescaling that interval to $[0,1]$.

* [`gap_anti`](./GapCalculus.lean#L33) makes the logarithmic difference nonincreasing. [`surplus_max`](./GapCalculus.lean#L45) identifies a stationary point as a global maximizer. [`gap_root`](./GapRoot.lean#L58) compares the two endpoints in the positive definite regularization, including the case of equal diagonal entries.
* [`local_stationary`](./LocalStationary.lean#L29) constructs a differentiable local choice by the implicit function theorem. [`envelope_jet`](./EnvelopeJet.lean#L16) controls the second derivative of the optimized value. [`concave_envelope`](./EnvelopeConcavity.lean#L54) takes the limit in all six masses and the regularization at once. [`envelope_scale`](./EnvelopeScale.lean#L20) proves positive homogeneity.
* [`picture_values`](./QubitSpectrum.lean#L46) and [`spread_order`](./SpreadOrder.lean#L38) compare the spectra after phase alignment. [`scalar_envelope`](./QubitPhases.lean#L79) covers arbitrary complex scalar amplitudes. [`separate_upper`](./EnvelopeSeparation.lean#L35) separates each point above the closed hypograph by a linear bound, and [`priced`](./EnvelopePrice.lean#L29) supplies its six coefficients.
* [`binary_increment`](./BinaryIncrement.lean#L26) is the resulting two-column inequality for any auxiliary positive semidefinite matrix. [`binary_initial`](./BinaryIncrement.lean#L43) takes zero auxiliary mass. [`binary_stationary`](./BinaryIncrement.lean#L34) applies when the auxiliary and total qubit logarithms have the same off-diagonal entry.

### Arbitrarily many columns

[`all_columns`](./AllColumns.lean#L32) proves compression for two block rows and any finite number of columns. The passage to many columns uses the reduction in [Adesso and Fang, Appendix B](https://arxiv.org/abs/2612.26557), with a local perturbation in three real coordinates.

* For each column, retain its Gram matrix, the real qubit formed from its two block norms, and the within-cell entropy correction. [`defect`](./CompressionDefect.lean#L16) is homogeneous of degree one in the column weights. [`defect_midpoint`](./CompressionDefect.lean#L35) proves convexity at midpoints for fixed qubit data.
* [`attain`](./SimplexPeak.lean#L48) normalizes a hypothetical violation. If the bound holds on every proper face, [`Peak.independent`](./PeakIndependence.lean#L18) proves injectivity of the linear qubit map. Its three-dimensional codomain leaves at most three columns.
* In the three-column case, [`log_level`](./KappaFiber.lean#L16) varies the diagonal difference while fixing the trace and the off-diagonal entry of the logarithm. [`cut_level`](./ThreeWeights.lean#L33) rescales the new weights until the remainder lies on a proper face. [`face_remove`](./FaceEstimate.lean#L53) then applies the stationary two-column bound. The remaining weight has strictly smaller mass, which contradicts maximality in [`simplex_bound`](./ThreeReduction.lean#L21).
* [`defect_nonpos`](./AllColumns.lean#L15) inducts over the number of columns. [`root_entropy`](./RootSpectrum.lean#L40) and [`table_offset`](./VectorTable.lean#L34) identify the two terms of the compressed entropy. [`two_row_compression`](./TwoRow.lean#L13) completes the inequality. Together with the six-block bound it gives [`upper_two_pure`](./TwoRow.lean#L22) and the mixed-state conclusion [`strong_upper_two`](./TwoRow.lean#L29).

## The three-dimensional skew-symmetric case

| Unconditional result | Lean declaration |
| --- | --- |
| A nonzero two-sided perturbation at rank at least two with at most three real linear constraints including trace | [`nonzero_direction`](./HermitianPlane.lean#L54), [`perturb_supported`](./SupportDirections.lean#L64), [`extreme_rank_one`](./FixedStatistics.lean#L22) |
| Finite pure-state decompositions preserving the constraints, in particular all three diagonal probabilities of a qutrit | [`fixed_statistics`](./FixedStatistics.lean#L36), [`fixed_diagonal`](./FixedStatistics.lean#L80) |
| Phase independence on the three paired edges and an upper bound for the convex roof | [`edge_signal`](./Phases.lean#L96), [`edge_roof`](./EdgeRoof.lean#L26) |
| Splitting the paired edges preserves the average conditional entanglement | [`EdgeWeights.split_retained`](./EdgeSplit.lean#L66) |
| A comparison of all power traces of the complements orders the entropies | [`entropy_of_moments`](./PowerComparison.lean#L92) |
| The alternating signs minimize the entropy at prescribed moduli, including zero coordinates | [`triangle_comparison`](./EntryComparison.lean#L91), [`signed_phase_minimum`](./OptimalPhase.lean#L10) |
| Concavity of the gain on the closed six-coordinate probability simplex | [`gain_concave`](./SixJensen.lean#L19), [`six_concavity`](./SixJensen.lean#L29) |

[`scaled_of_blocks`](./SixJensen.lean#L41) reduces the scaled skew-symmetric case to [`SixBlockEstimate`](./SixReduction.lean#L13), the scalar comparison in Lemma S1(ii). The reduction uses [`diagonal_ensemble`](./DiagonalTests.lean#L57) to turn the comparison for arbitrary diagonal costs into an ensemble with the prescribed probabilities.

### Optimal phases in Section S2

[`xlogx`](./EntropyIntegral.lean#L54) integrates two one-signed terms, with the zero eigenvalue included. [`det_ratio`](./LogDeterminant.lean#L45) sums the identity in a spectral basis and cancels the equal trace terms. [`det_gap`](./CyclicDeterminant.lean#L61) isolates the two cyclic products of the three by three determinant. [`positive`](./PhasePositive.lean#L39) proves positivity under every choice of off-diagonal phases by taking entrywise moduli of the test vector. [`gain`](./PhaseDeterminant.lean#L36) integrates the resulting nonnegative log ratio and [`gain_psd`](./PhaseDeterminant.lean#L45) takes the limit of positive shifts. [`gram_off`](./TrianglePhases.lean#L18) uses the unique common column of each pair of rows. [`optimal_phases`](./PhaseMinimum.lean#L19) and [`optimal_shift`](./PhaseMinimum.lean#L13) apply the same comparison to the original and shifted matrices.

### Proof of concavity

For $X$ with the prescribed signs and square-root amplitudes, put $F_\varepsilon(X)=g(XX^*+\varepsilon I)$. The regularization allows singular $X$. At a point on an open probability segment, let $G$ be the amplitude velocity. A second curve changes only the phases, has velocity $iG$ and has the same acceleration. Both Gram matrices therefore have the same second derivative. The phase curve has a maximum of $F_\varepsilon$ by [`shifted_phase`](./ShiftedState.lean#L52).

* [`deriv_cfc_positive`](./DividedDifferences.lean#L65) differentiates a matrix function using continuous divided differences, including repeated eigenvalues. [`deriv_g_velocity`](./TraceDerivative.lean#L71) applies this formula to the entropy derivative.
* In a spectral basis for $XX^*+\varepsilon I$ with eigenvalues $a_i$, put $M=GX^*$ in the same basis. The difference of the squared entries of the two Gram velocities is $4\operatorname{Re}(M_{ij}M_{ji})$. [`log_diff_bounds`](./LogMean.lean#L35) bounds the logarithmic divided difference by $1/\sqrt{a_i a_j}$. [`spectral_young`](./LogYoung.lean#L22) and [`spectralEnergy_le`](./SpectralProjection.lean#L70) give the summed bound $4\lVert G\rVert_2^2$ in Hilbert–Schmidt norm.
* [`compare_curves`](./CurveComparison.lean#L16) and [`FaceMotion.energy`](./RadialCurve.lean#L64) identify the upper bound with the curvature of the negative Shannon entropy. Coordinates vanishing along an entire segment contribute zero.
* [`segment_concave`](./GainCurvature.lean#L65) proves concavity on each closed segment for $\varepsilon>0$. [`continuous_gainAt`](./Gain.lean#L44) allows passage to the limit at $\varepsilon=0$.

### Lemma S3 with arbitrary signs and rectangular blocks

[`six_block_matrix`](./SixMatrix.lean#L11) gives the scalar maximum in Lemma S1(ii). For Lemma S3, [`six_blocks`](./SixSigns.lean#L36) takes the original block matrix $Z$ and any real matrix $L$ with the prescribed moduli and opposite weak signs in each column. [`matrixEntropy`](./SixMatrix.lean#L30) uses normalized squared singular values and assigns value zero to a zero block. [`six_blocks_row_phase`](./MatrixInvariance.lean#L35) allows an additional unit phase on each row.

* [`ColumnSigns.gram`](./SignedGram.lean#L59) proves independence of $LL^*$ from the column sign choices. [`signed_max_moduli`](./ModuliCone.lean#L36) compares all complex matrices of those moduli at arbitrary scale.
* [`gain_homogeneous`](./GainCone.lean#L34) and [`gain_concave_cone`](./GainCone.lean#L80) extend the gain calculation to the entire nonnegative cone, including the origin.
* [`roots_M`](./SignSpectrum.lean#L28) and [`roots_P`](./SignSpectrum.lean#L35) give the spectra $\{3,3,0\}$ and $\{4,1,1\}$. [`difference`](./SignSpectrum.lean#L50) computes the entropy difference $\frac13\log(16/27)$. For $Z=M/\sqrt6$, [`equality`](./SignExample.lean#L48) proves equality with signed norms, while [`all_positive_fails`](./SignExample.lean#L53) gives a strict violation with all six positive norms.

## Main results

The statements below instantiate the analytic estimates inside their proofs. The rank conditions are the ones in the paper. All entropy and rate expressions use natural logarithms.

| Statement | Lean declaration |
| --- | --- |
| Theorem 1 for all joint states | [`strong_eligible`](./TwoRow.lean#L35), [`strong_rank_two`](./RankConsequences.lean#L17), [`strong_upper_two`](./TwoRow.lean#L29) |
| Corollary 2 for either channel condition | [`corollary_two`](./MainResults.lean#L36) |
| Corollary 3 for either condition on the state | [`corollary_three`](./MainResults.lean#L42) |
| Corollary 4 for products and correlated states | [`corollary_four`](./MainResults.lean#L47), [`corollary_four_correlated`](./MainResults.lean#L52) |
| Corollary 5 on the support of a given average input | [`corollary_five_local`](./MainResults.lean#L66), [`fixed_with_mutual`](./MainResults.lean#L57) |
| Corollary 5 for all averages and all finite block lengths | [`corollary_five_fixed`](./MainResults.lean#L73), [`eligible_block_chi`](./MainResults.lean#L79) |
| Corollary 5 for Holevo information and classical capacity | [`corollary_five`](./MainResults.lean#L86) |
| Lemma S1 for two blocks and six blocks | [`two_block`](./CycleClosure.lean#L11), [`six_block`](./CycleClosure.lean#L18), [`two_block_matrix`](./CycleClosure.lean#L24) |

### Necessary conditions for a violation

| Conclusion | Lean declaration |
| --- | --- |
| Equal Schmidt support dimensions, lower bound of three and both image tests | [`pure_witness`](./WitnessResults.lean#L15) |
| Mixed inputs must have Schmidt number at least three | [`schmidt_number_bound`](./RankConsequences.lean#L50), [`mixed_witness`](./WitnessResults.lean#L23) |
| The two marginal supports of any violating input | [`witness_supports`](./WitnessResults.lean#L27) |
| Lower bounds for both input, output and environment dimensions, and both Choi ranks | [`counterexample_dimensions`](./WitnessResults.lean#L39), [`counterexample_choi`](./WitnessResults.lean#L45) |
| At least two input qubits and two output qubits per channel | [`LargeDilation.qubits`](./Counterexamples.lean#L72) |
| Full input support for a qutrit and an invertible matrix in the three-qutrit case | [`qutrit_witness`](./WitnessResults.lean#L57), [`qutrit_invertible`](./WitnessResults.lean#L77) |

### The chosen measurement and the relative entropy term

[`retained_two`](./MainResults.lean#L19) keeps the average entanglement of the specified ensemble. [`retained_two_kl`](./MainResults.lean#L26) also keeps the classical relative entropy inside the first convex roof.

* [`postInput_matrix`](./InputBlocks.lean#L57) identifies the diagonal blocks of the mixed channel input, including zero-probability outcomes. [`qubit_input_reference`](./ChannelInterpretation.lean#L70) gives the bound for an arbitrary reference. [`qubit_reference_minimum`](./ChannelInterpretation.lean#L91) replaces the first term by the minimum output entropy.
* [`rank_one_input_product`](./ChannelInterpretation.lean#L29) and [`rank_one_input_exact`](./ChannelInterpretation.lean#L57) give the product structure and equality at a rank-one input marginal.
* For the two matrix units in [`two_label_matrices`](./RelativeEntropyExample.lean#L72), both marginals have zero entanglement of formation. [`log_two_gain`](./RelativeEntropyExample.lean#L82) computes the full $\log 2$ correction. [`copied_example`](./RelativeEntropyExample.lean#L58) proves the same identity with $\log n$ for $n$ equally weighted labels.

### Why the retained average can fail at rank three

[`counterexample`](./RankThreeExample.lean#L22) states the failure for a specified Schmidt decomposition and the validity of Theorem 1B for the same state. All registers, vectors and measurements are explicit.

* [`state_definition`](./WeightAmplitudes.lean#L25) identifies the purification of the symmetric three-qubit projector. [`symmetric_support`](./SymmetricThree.lean#L54) characterizes its range by Hamming weight. [`weight_term`](./DickeWeights.lean#L33) and [`sum_contributions`](./DickeWeights.lean#L42) give the two weights $(3-i)/12$ and $(i+1)/12$. [`marginal_DF`](./ThreeFrames.lean#L51) and [`marginal_BD`](./WeightAmplitudes.lean#L41) identify both two-qubit marginals.
* [`schmidtMate_conjugate`](./SchmidtMate.lean#L35), [`schmidtMate_inner`](./SchmidtMate.lean#L46) and [`schmidtMate_inverse`](./SchmidtMate.lean#L55) prove antiunitarity on the two supports. [`bell_mate`](./BellFrames.lean#L52) and [`bell_decomposition`](./BellFrames.lean#L57) identify the corresponding bases. [`bell_measurement`](./BellMean.lean#L36) and [`bell_average`](./BellMean.lean#L46) give three equiprobable Bell outcomes with mean entropy $\log 2$.
* [`projection_identity`](./ThreeContraction.lean#L42) and [`contraction_attained`](./ThreeEndpoint.lean#L46) establish the sharp squared overlap $3/4$. [`minimum_BE`](./ThreeFailure.lean#L30) proves that the least entropy on the full support is $h(1/4)$. The excess in [`minimum_excess`](./ThreeFailure.lean#L39) is $\frac14\log(4096/2187)>0$ by [`entropy_gap_pos`](./ThreeEndpoint.lean#L62) and [`entropy_gap`](./ThreeEndpoint.lean#L52).
* [`pauli_eigen`](./PauliEigenvectors.lean#L27) gives the six Pauli eigenvectors. [`pauli_expansion`](./PauliEnsemble.lean#L31) and [`pauli_projector`](./PauliEnsemble.lean#L41) prove both matrix identities for their product ensemble. Hence [`formation_DF`](./PauliEnsemble.lean#L54) gives $E_F(D:F)=0$, while [`retained_fails`](./ThreeFailure.lean#L44) uses the strictly larger Bell average.

## Qutrit examples

The two states are normalized projections onto the ranges of [`first`](./QutritFrames.lean#L50) and [`second`](./QutritFrames.lean#L52). The columns are indexed from zero. The second frame orders its columns as $K_{12},K_{13},K_{23}$.

| Property | Identity and upper triangular matrix | Scaled alternating matrices |
| --- | --- | --- |
| Orthonormality | [`first_orthogonal`](./QutritFrames.lean#L37) | [`second_orthogonal`](./QutritFrames.lean#L44) |
| Joint rank and maximum Schmidt rank | $(2,3)$ in [`first_pair`](./QutritIndependence.lean#L79) | $(3,2)$ in [`second_pair`](./QutritIndependence.lean#L88) |
| Both local supports are full | [`first_local`](./QutritIndependence.lean#L29) | [`second_local`](./QutritIndependence.lean#L63) |
| Negative partial transposes | [`schur_diagonals`](./FirstNPT.lean#L36), [`first_npt`](./FirstNPT.lean#L76) | [`second_minor`](./SecondNPT.lean#L30), [`second_complement_minor`](./SecondNPT.lean#L38) |
| Neither channel is entanglement breaking | [`first_not_breaking`](./FirstNPT.lean#L85) | [`second_not_breaking`](./SecondNPT.lean#L66) |
| Full trace norm on a pair of environment outputs | $(1+\sqrt{5})/3$ in [`first_distance`](./QutritNoise.lean#L39) | $9/5$ in [`second_distance`](./QutritNoise.lean#L56) |

* [`independence`](./QutritIndependence.lean#L97) proves the two strict separations. [`second_space`](./QutritSpaces.lean#L34) identifies the whole second image as the scaled alternating space. Its nonzero members have [`constant_rank`](./QutritSpaces.lean#L47). A three-dimensional row and column space contains a [`cross_rank_one`](./CrossWitness.lean#L24) witness, yielding [`second_no_cross`](./QutritIndependence.lean#L94).
* Before scaling, [`equal_weights`](./UnfilteredEntropy.lean#L35) and [`unfiltered_entropy`](./UnfilteredEntropy.lean#L53) give the weight $1/2$ for each nonzero squared Schmidt coefficient and entropy $\log 2$. The diagonal entries in [`second_left`](./QutritMarginals.lean#L67) give $h(1/5)$ and $h(1/10)$ for the first two columns after scaling. [`filtered_strict`](./FilteredEntropy.lean#L27) proves strict inequality.
* [`not_breaking_of_npt`](./BreakingTest.lean#L67) uses a maximally entangled input with an untouched reference. [`entangled_outputs`](./QutritExamples.lean#L33) establishes entanglement of all four normalized Choi outputs. [`first_environment_spectrum`](./QutritNoise.lean#L25) counts the eigenvalues with multiplicity. [`noise_exclusion`](./EnvironmentDiameter.lean#L39) puts each full-input diameter above one.
* [`minimum_equalities`](./QutritExamples.lean#L18) and [`communication_equalities`](./QutritExamples.lean#L23) apply to every partner channel.

## Asymptotic statements

The finite-copy proofs [`peel_many`](./Peeling.lean#L72) and [`StrongChannel.blockChi_add_tail`](./Capacity.lean#L49) allow an arbitrary extra factor. They apply the single-copy hypothesis to one factor at a time. No rank bound is needed on a tensor power.

[`EC`](./Powers.lean#L103) denotes the regularized entanglement of formation. The operational identification with LOCC preparation cost (Hayden, Horodecki and Terhal) is outside this project. [`capacity`](./Capacity.lean#L22) uses Lean-QIT's operational definition of unassisted classical capacity. The [HSW theorem](https://github.com/QuAIR/Lean-QIT/blob/8a931d4bda61ba503cfc0728704cfef5dedf2cff/QIT/Coding/Classical/HSWLimit.lean#L524) supplies the coding theorem and converse. The conversion from bits to nats multiplies by $\log 2$.

[Build and verification commands](../README.md#verification) · [Inspect assumptions](../verification/Axioms.lean)
