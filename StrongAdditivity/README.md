# Lean proof guide

**Strong additivity of minimum output von Neumann entropy for all qubit-input channels**

Guocheng Zhen and Xin Wang

[Results](../README.md) · [Paper index](./PaperIndex.md) · [Statements](../verification/Statements.lean) · [Dependencies](../verification/ProofRoute.lean) · [Axioms](../verification/Axioms.lean) · [Kernel replay](../verification/Replay.lean)

The proof starts with the two rank conditions in Theorem 1. Sections S1 and S2 reduce them to the two forms of Lemma S1. Sections S3–S6 prove that lemma by a common argument. The final sections of this guide return to the channel statements, the asymptotic rates and the examples.

[Foundations](#foundations) · [S1](#s1-the-rank-of-a-marginal) · [S2](#s2-the-rank-of-vectors-in-the-support) · [S3](#s3-maximizers-and-repair) · [S4](#s4-two-copy-variations) · [S5](#s5-frequency-transport) · [S6](#s6-a-common-basis) · [Consequences](#main-results)

## The bipartitions

The state $\omega$ has type `State ((B × E) × (D × F))`. The map [`groupPairs`](./Wires.lean#L33) permutes it to `State ((B × D) × (E × F))`. Theorem 1 asks for

$$
E_F(\omega_{BE})+E_F(\omega_{DF})\le E_F(\omega_{BD:EF}).
$$

For $K=\operatorname{supp}\omega_{BE}$, [`Eligible`](./Support.lean#L120) means $\dim K\le2$ or every vector in $K$ has Schmidt rank at most two. The latter quantifies over all linear combinations.

## Foundations

[`Paper.formation_min`](./PaperStatements.lean#L26) and [`Paper.fixed_max`](./PaperStatements.lean#L112) give the extrema over the finite ensembles in the paper. [`Paper.ensemble_bijection`](./PositiveEnsembles.lean#L41) proves exact transport after dropping zero-weight labels. The restriction preserves every weighted objective. [`Paper.theorem_one`](./PaperStatements.lean#L61) restates the main inequality using the matrix range and the spectral definition of entropy.

The Lean declarations belong to the namespace `StrongAdditivity`. Each link points to a definition or proof.

| Mathematical statement | Lean declaration |
| --- | --- |
| Natural-log spectral formula, including zero eigenvalues | [`entropy_spectral`](./Entropy.lean#L19) |
| Concavity and subadditivity | [`entropy_concave`](./EntropyBounds.lean#L16), [`entropy_subadditive`](./EntropyBounds.lean#L26) |
| For a pure state each marginal rank equals the Schmidt rank | [`rank_left`](./Support.lean#L105) |
| Spectral decomposition of a state | [`spectral_mix`](./Mixture.lean#L96) |
| Support of each positive-weight term lies inside the support of the average | [`Law.supp_le_mix`](./Inheritance.lean#L18) |
| Compactness of the family of finite averages | [`isCompact_hull`](./Convex.lean#L96) |
| Separation by arbitrary linear costs, including boundary states | [`hull_cost_le_of_tests`](./Convex.lean#L131), [`EF_le_of_tests`](./Formation.lean#L73) |
| Existence of a minimizing pure-state ensemble | [`roof_attained`](./Roof.lean#L95), [`EF_attained`](./Formation.lean#L48) |
| Convexity and pure-state value of entanglement of formation | [`EF_convex`](./Formation.lean#L58), [`EF_pure`](./Formation.lean#L64) |
| Upper bound on products in Corollary 3 | [`EF_subadditive`](./Strong.lean#L98) |

| State and channel identities | Lean declaration |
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

## S1. The rank of a marginal

In a minimizing ensemble for the regrouped state, the support of every positive-weight component's $BE$ marginal lies in the support of $\omega_{BE}$. Both rank conditions pass to these subspaces. [`strong_of_pure_on_support`](./Strong.lean#L42) applies the pure-state inequality to the components and uses convexity of the two marginal roofs. [`strongAt_of_eligible`](./Criteria.lean#L54) treats the two hypotheses separately.

For a pure state with rank-one first marginal, [`pure_rank_one_equality`](./RankOne.lean#L43) proves equality by factorization. At rank two, [`rank_expansion`](./Expansion.lean#L107) chooses a frame of the support. [`expand_in`](./Expansion.lean#L58) also accepts a frame chosen in advance. In [`rank_two_in_frame`](./FrameRetention.lean#L23), the entry $\rho_{ij}$ is $\operatorname{Tr}(Y_j^*Y_i)$, each outcome has positive probability $p_i=\lVert Y_i\rVert_2^2$, and every Hermitian cost acts by $\operatorname{Tr}(C\rho)$. The resulting entropy estimate is [`retained_matrices`](./FrameRetention.lean#L53).

The argument uses all Hermitian costs, since the diagonal of $\rho$ alone would lose the overlap of the two blocks.

### The supporting cost in Section S1

[`support_cone`](./SupportingCone.lean#L16) applies the Riesz extension theorem to a homogeneous epigraph. [`shift_by_full`](./RoofInterior.lean#L23) proves the interior condition by shifting each Hermitian direction by a multiple of the full-rank state. [`roof_support`](./RoofSupporting.lean#L45) obtains the supporting functional at the minimum of the convex roof. [`kl_support`](./LogCharge.lean#L14) represents it by a Hermitian matrix $H$. [`logCharge`](./LogCharge.lean#L27) uses $-H-\operatorname{diag}(\log p)$, and [`logCharge_scalar`](./LogCharge.lean#L40) and [`logCharge_blocks`](./LogCharge.lean#L46) compute the two objectives for that cost. [`supported_kl`](./AffineKL.lean#L14) applies Lemma S1(i) to this pair. [`supported_retained`](./AffineKL.lean#L23) drops the nonnegative relative entropy in the roof.

[`branch_ensemble`](./Branches.lean#L93) identifies the ensemble on $DF$. Its mean entropy bounds the second roof by [`EF_le_retained`](./Branches.lean#L108). The first roof is recovered by [`msw_roof`](./Inputs.lean#L94) after dropping the relative entropy with [`outputRoof_le_kl`](./Scalar.lean#L77). This gives [`rank_two_retained`](./RankTwo.lean#L20), then [`pure_rank_two_of_scalar`](./RankTwo.lean#L29) and [`strongAt_rank_two`](./Criteria.lean#L35).

### Matrix formulation of Lemma S1

The matrix proof uses $g(P)=\operatorname{Tr}(P\log P)$ via continuous functional calculus for $t\log t$ and $G(X)=g(XX^*)$. With $\mathcal K Y=\sum_i K_i\otimes Y_i$, the objective is

$$
J_0(Y)=G(\mathcal K Y)-\sum_iG(Y_i)-\operatorname{Re}\sum_{i,j}C_{ij}\operatorname{Tr}(Y_i^*Y_j).
$$

| Step | Verified declaration |
| --- | --- |
| Normalization and the zero-block convention | [`g_scaled_state`](./XLogX.lean#L70), [`G_branch`](./XLogX.lean#L85) |
| Rectangular blocks, complex overlaps and the real value of a Hermitian cost | [`block_gram`](./Blocks.lean#L47), [`blockCost_real`](./Blocks.lean#L89), [`combine_eq`](./Blocks.lean#L104) |
| Equality with the entropy formulation at each tuple | [`J₀_eq`](./Objective.lean#L21), [`Jscalar_eq`](./Objective.lean#L33) |
| Attainment of the scalar maximum on the unit sphere | [`scalar_maximum`](./Objective.lean#L55) |
| Equivalence of [`MatrixTwoBlock`](./Objective.lean#L75) with the two-block comparison | [`twoBlock_iff_matrix`](./Objective.lean#L84) |
| Direct sums and scalar homogeneity | [`G_blockDiagonal`](./DirectSum.lean#L35), [`Jscalar_normalized`](./ScalarScaling.lean#L60) |
| Lemma S1 for diagonal tuples with arbitrary numbers of blocks | [`diagonal_average`](./Diagonal.lean#L55), [`scalarDominance_diagonal`](./Diagonal.lean#L73) |
| Conditional entropy representation and uniform continuity over all block sizes | [`blockObjective_conditional`](./Conditionals.lean#L64), [`uniform_blocks`](./Uniform.lean#L47) |
| Normalized trace distance after deleting off-diagonal mass | [`truncate_distance`](./Truncation.lean#L62) |
| Rectangular isometric changes of coordinates and padding to square blocks | [`J₀_transport`](./Padding.lean#L36), [`dominance_of_square`](./Padding.lean#L57) |

The quantifiers in [`two_block_matrix`](./CycleClosure.lean#L24) and [`six_block_matrix`](./SixMatrix.lean#L11) choose the maximizing scalar vector before the dimensions of the rectangular blocks. In part (ii), [`six_matrix_unit`](./CycleClosure.lean#L27) identifies each coefficient with its indicated matrix unit. The proof of scalar comparison continues in S3 below.

### The chosen measurement and the relative entropy term

[`retained_two`](./MainResults.lean#L19) keeps the average entanglement of the specified ensemble. [`retained_two_kl`](./MainResults.lean#L70) also keeps the classical relative entropy inside the first convex roof.

* [`postInput_matrix`](./InputBlocks.lean#L57) identifies the diagonal blocks of the mixed channel input, including zero-probability outcomes. [`qubit_input_reference`](./ChannelInterpretation.lean#L55) gives the bound for an arbitrary reference. [`qubit_reference_minimum`](./ChannelInterpretation.lean#L76) replaces the first term by the minimum output entropy.
* [`rank_one_input_product`](./ChannelInterpretation.lean#L14) and [`rank_one_input_exact`](./ChannelInterpretation.lean#L42) give the product structure and equality at a rank-one input marginal.
* For the two matrix units in [`two_label_matrices`](./RelativeEntropyExample.lean#L72), both marginals have zero entanglement of formation. [`log_two_gain`](./RelativeEntropyExample.lean#L82) computes the full $\log 2$ correction. [`copied_example`](./RelativeEntropyExample.lean#L58) proves the same identity with $\log n$ for $n$ equally weighted labels.
* [`copied_marginals`](./ExampleEnsembles.lean#L24) exhibits separability of both marginals and the two equal outcome weights. [`copy_penalized`](./RelativeEntropyExample.lean#L44) proves that the entropy and the relative entropy sum to the same constant for every pure input.

### Why the retained average can fail at rank three

[`counterexample`](./RankThreeExample.lean#L22) states the failure for a specified Schmidt decomposition and the validity of Theorem 1B for the same state. All registers, vectors and measurements are explicit.

* [`state_definition`](./WeightAmplitudes.lean#L25) identifies the purification of the symmetric three-qubit projector. [`symmetric_support`](./SymmetricThree.lean#L54) characterizes its range by Hamming weight. [`weight_term`](./DickeWeights.lean#L33) and [`sum_contributions`](./DickeWeights.lean#L42) give the two weights $(3-i)/12$ and $(i+1)/12$. [`marginal_DF`](./ThreeFrames.lean#L51) and [`marginal_BD`](./WeightAmplitudes.lean#L41) identify both two-qubit marginals.
* [`schmidtMate_conjugate`](./SchmidtMate.lean#L35), [`schmidtMate_inner`](./SchmidtMate.lean#L46) and [`schmidtMate_inverse`](./SchmidtMate.lean#L55) prove antiunitarity on the two supports. [`bell_mate`](./BellFrames.lean#L52) and [`bell_decomposition`](./BellFrames.lean#L57) identify the corresponding bases. [`bell_measurement`](./BellMean.lean#L36) and [`bell_average`](./BellMean.lean#L46) give three equiprobable Bell outcomes with mean entropy $\log 2$.
* [`projection_identity`](./ThreeContraction.lean#L42) and [`contraction_attained`](./ThreeEndpoint.lean#L46) establish the sharp squared overlap $3/4$. [`minimum_BE`](./ThreeFailure.lean#L30) proves that the least entropy on the full support is $h(1/4)$. The excess in [`minimum_excess`](./ThreeFailure.lean#L39) is $\frac14\log(4096/2187)>0$ by [`entropy_gap_pos`](./ThreeEndpoint.lean#L62) and [`entropy_gap`](./ThreeEndpoint.lean#L52).
* [`pauli_eigen`](./PauliEigenvectors.lean#L27) gives the six Pauli eigenvectors. [`pauli_expansion`](./PauliEnsemble.lean#L31) and [`pauli_projector`](./PauliEnsemble.lean#L41) prove both matrix identities for their product ensemble. Hence [`formation_DF`](./PauliEnsemble.lean#L54) gives $E_F(D:F)=0$, while [`retained_fails`](./ThreeFailure.lean#L44) uses the strictly larger Bell average.
* [`RankThree.separable_DF`](./ExampleEnsembles.lean#L36) verifies separability directly. [`RankThree.first_minimum`](./RankThreeChannels.lean#L12) and [`RankThree.second_minimum`](./RankThreeChannels.lean#L28) give $h(1/4)$ and zero. [`RankThree.product_minimum`](./RankThreeChannels.lean#L34) applies Corollary 2 to show that the product channel has minimum $h(1/4)$.

## S2. The rank of vectors in the support

[`upper_via_classification`](./ClassifiedReduction.lean#L21) starts with [`restrict_local`](./RestrictLocal.lean#L38). The inclusions of both local supports are isometries. [`EF_local`](./LocalLift.lean#L43) and [`pureBound_local`](./LocalLift.lean#L74) preserve the relevant entropies. In [`full_local_cases`](./ClassifiedReduction.lean#L10) the dimensions of the reduced spaces determine whether to apply [`small_of_compression`](./SmallReduction.lean#L70) or Lemma S2.

### Lemma S2 with full local supports

The proof includes the bounded-rank classification needed here. The two invertible transformations in the algebraic classification are used only to describe the subspace. The subsequent changes of basis in the entropy argument are unitary.

| Step | Lean proof |
| --- | --- |
| Spanning ranges and zero common kernel | [`reduced_of_full`](./ReducedSpace.lean#L20) · [`ranges_transpose_iff`](./ReducedKernel.lean#L11) · [`reduced_iff_kernel`](./ReducedKernel.lean#L54) |
| At upper rank one the matrices have a common range line or a common row direction | [`RankSpace.upper_one_dichotomy`](./CommonLine.lean#L17) · [`RankSpace.CommonLine.dimension`](./ReducedRanks.lean#L14) |
| When both local dimensions are at least three the maximum rank is exactly two | [`Reduced.upper_two`](./ReducedRanks.lean#L32) |
| Equations from the coefficients of bordered three-by-three minors | [`RankSpace.border_equations`](./RankMinor.lean#L14) · [`RankSpace.Pivot.has_chart`](./RankChart.lean#L11) |
| The row and column case, and the alternating factorization | [`RankSpace.Chart.separated_cross`](./RankLine.lean#L50) · [`RankSpace.Chart.alternating_of_mixed`](./RankAlternating.lean#L31) · [`classify_support`](./Classification.lean#L59) |
| A proper alternating subspace falls under the first alternative | [`RankSpace.proper_image_cross`](./ProperAlternating.lean#L68) · [`equivalent_alternating`](./EquivalentAlternating.lean#L40) · [`reduced_rank_cases`](./EquivalentAlternating.lean#L69) |
| Hyperplane and line adapted to orthonormal bases | [`cross_hyperplane`](./CrossHyperplane.lean#L37) · [`ket_axis`](./UnitaryCross.lean#L12) · [`unitary_cross`](./UnitaryCross.lean#L35) |
| Congruence, singular value decomposition and the positive diagonal factor | [`skew_congruence`](./SkewCongruence.lean#L18) · [`common_factor`](./CommonFactor.lean#L28) · [`alternating_bases`](./SkewBases.lean#L27) · [`EquivalentAlternating.unitary`](./ExactClassification.lean#L53) |

[`support_classification`](./ExactClassification.lean#L71) gives the alternatives [`UnitaryCross`](./UnitaryCross.lean#L31) and [`FullScaledSkew`](./ExactClassification.lean#L14). In the second case the two local dimensions equal three and the space is the full $\Lambda\mathcal A_3$ in the new coordinates. [`reduced_classification`](./ExactClassification.lean#L60) gives the corresponding statement directly for a subspace.

### One row and one column

[`UnitaryCross.cross`](./SupportForms.lean#L30) identifies the row and column condition with the sum of two product subspaces. [`mixed_star`](./MixedStar.lean#L26) proves strong superadditivity on these supports for correlated extensions. The proof uses [`cross_of_rows`](./MixedStar.lean#L15) and the three occupied positions of a two-by-two array in [`corner_two_rows`](./CornerRows.lean#L21). The reduction to a pure state stays within the support.

[`Reset.InCross.channel`](./ResetMap.lean#L41) derives the contraction and pure reset term in the channel formula. [`Reset.dilation`](./ResetDilation.lean#L49) and [`Reset.representation`](./ResetDilation.lean#L53) supply its converse. The resulting equivalence is [`Reset.characterization`](./ResetChannels.lean#L27), with the minimum output statement in [`Reset.minimum`](./ResetChannels.lean#L55).

### Small local dimensions

The small-dimension case uses [`two_row_compression`](./TwoRow.lean#L13). For a normalized array of two rows of blocks this bounds the entropy of the array from below by the entropy of the matrix of block Hilbert–Schmidt norms plus the mean entropy within blocks. The proof of this input to S2 is given [separately](./TwoRowProof.md).

The reduction to two rows uses an exact finite-dimensional alignment. Given rectangular amplitudes $A,B$, [`polar_right`](./Polar.lean#L18) chooses a unitary $W$ so that $A^*BW$ is positive semidefinite. Put $C=BW$ and $R=A+C$. [`gram_effect`](./GramEffect.lean#L25) constructs a positive contraction $D$ with $DR=C$, including singular Gram matrices. Measuring in eigenbases of $D$ and $W$ gives [`two_row_alignment`](./RowAlignment.lean#L41).

For the first marginal, [`EF_phase_bound`](./PhaseEnsemble.lean#L30) applies concavity of entropy after a local phase correction depending on the measurement outcome. [`aligned_roof`](./AlignedRoof.lean#L20) computes the averaged qubit state. In [`two_row_basis`](./SmallReduction.lean#L20) only the basis on the first pair changes in the full array. The measurement on the other pair is used solely to exhibit a decomposition of the first marginal. [`small_of_compression`](./SmallReduction.lean#L70) also covers smaller dimensions and the other ordering of the parties.

### The scaled alternating space

[`pure_scaled`](./SkewTransfer.lean#L52) transports the estimate to the normalized edge frame by local isometries. [`scaled_of_blocks`](./SixJensen.lean#L30) uses [`six_from_blocks`](./SixJensen.lean#L25) and the signed estimate at the specified squared moduli. The two entries on each edge are proportional to the same amplitude. The sign and paired weights preserve the conditional entropy when that amplitude is split.

| Decomposition | Lean declaration |
| --- | --- |
| A nonzero two-sided perturbation at rank at least two with at most three real linear constraints including trace | [`nonzero_direction`](./HermitianPlane.lean#L54), [`perturb_supported`](./SupportDirections.lean#L64), [`extreme_rank_one`](./FixedStatistics.lean#L22) |
| Finite pure-state decompositions preserving the constraints, in particular all three diagonal probabilities of a qutrit | [`fixed_statistics`](./FixedStatistics.lean#L36), [`fixed_diagonal`](./FixedStatistics.lean#L80) |
| Phase independence on the three paired edges and an upper bound for the convex roof | [`edge_signal`](./Phases.lean#L96), [`edge_roof`](./EdgeRoof.lean#L26) |
| Splitting the paired edges preserves the average conditional entanglement | [`EdgeWeights.split_retained`](./EdgeSplit.lean#L66) |

### The phase comparison

[`xlogx`](./EntropyIntegral.lean#L54) integrates two one-signed terms, with the zero eigenvalue included. [`det_ratio`](./LogDeterminant.lean#L45) sums the identity in a spectral basis and cancels the equal trace terms. [`det_gap`](./CyclicDeterminant.lean#L61) isolates the two cyclic products of the three by three determinant. [`positive`](./PhasePositive.lean#L39) proves positivity under every choice of off-diagonal phases by taking entrywise moduli of the test vector. [`gain`](./PhaseDeterminant.lean#L36) integrates the resulting nonnegative log ratio and [`gain_psd`](./PhaseDeterminant.lean#L45) takes the limit of positive shifts. [`gram_off`](./TrianglePhases.lean#L18) uses the unique common column of each pair of rows. [`optimal_phases`](./PhaseMinimum.lean#L19) and [`optimal_shift`](./PhaseMinimum.lean#L13) apply the same comparison to the original and shifted matrices.

### The column inequality and concavity

For positive masses let $A=LL^{\mathsf T}+\varepsilon I$. The column computation takes place at $\varepsilon>0$. [`Six.Axes.differential_integral`](./MeanIntegrals.lean#L37) and [`Six.Axes.omega_integral`](./MeanIntegrals.lean#L52) represent the differential of the logarithm and its inverse. [`Six.Axes.omega_L`](./MeanOperators.lean#L42) establishes the inverse identity.

1. [`Six.Moving.curv`](./GainVariation.lean#L17) computes the second derivative along a line in the masses. [`Six.column_dot`](./ColumnDot.lean#L18) and [`Six.dot`](./ColumnCauchy.lean#L21) express the first derivative pairing column by column.
2. Varying the phases at fixed moduli gives [`Six.Axes.skew_hessian`](./SkewCurvature.lean#L45). Inverting the comparison on real skew-symmetric matrices yields [`Six.Axes.skew`](./SkewInversion.lean#L37). The sign needed for the diagonal weights follows from [`Six.Axes.kappa_pos`](./KappaPositive.lean#L19).
3. [`Six.mean_geometric`](./MeanComparison.lean#L36) gives the comparison of the logarithmic and geometric means used in [`Six.Axes.logmean`](./MeanGap.lean#L42). The exterior-coordinate identity [`Six.Axes.wedge_eq`](./WedgeForm.lean#L48) and the bound [`Six.Axes.wedge`](./WedgeForm.lean#L55) give [`Six.Axes.wedge_cs`](./WedgeCauchy.lean#L47) by Cauchy–Schwarz.
4. [`Six.Axes.column_augmented`](./ColumnEstimate.lean#L17) and [`Six.Axes.column`](./ColumnEstimate.lean#L38) imply [`Six.Axes.hessian_bound`](./ColumnCauchy.lean#L48). [`Six.Axes.curvature_nonpos`](./ColumnPenalty.lean#L36) and [`Six.interior_concave`](./InteriorGain.lean#L51) give concavity for the regularized problem. [`Six.closed_regularized`](./ClosedGain.lean#L25) and [`Six.closed_concave`](./ClosedGain.lean#L46) pass to the boundary and remove the shift.

Homogeneity forces the intercept of an upper supporting affine functional to vanish. [`Six.support_gain`](./SupportGain.lean#L46) supplies the six real coefficients. The phase comparison gives [`Six.supporting_scalar`](./SupportingModuli.lean#L14), so Lemma S1(ii) applies with their diagonal cost. [`Six.positive_approximation`](./NormalizedTuples.lean#L14) removes the assumption that every block is nonzero in [`Six.prescribed_moduli`](./PrescribedModuli.lean#L38).

### Lemma S3 with arbitrary signs and rectangular blocks

[`six_block_matrix`](./SixMatrix.lean#L11) gives the scalar maximum in Lemma S1(ii). For Lemma S3, [`six_blocks`](./SixSigns.lean#L36) takes the original block matrix $Z$ and any real matrix $L$ with the prescribed moduli and opposite weak signs in each column. [`matrixEntropy`](./SixMatrix.lean#L24) uses normalized squared singular values and assigns value zero to a zero block. [`six_blocks_row_phase`](./MatrixInvariance.lean#L35) allows an additional unit phase on each row. [`Paper.six_blocks_dependent`](./BlockPadding.lean#L71) uses separate finite types for each row and column, including empty types, and pads the full matrix by two isometries.

* [`ColumnSigns.gram`](./SignedGram.lean#L59) proves independence of $LL^*$ from the column sign choices. [`signed_max_moduli`](./ModuliCone.lean#L36) compares all complex matrices of those moduli at arbitrary scale.
* [`roots_M`](./SignSpectrum.lean#L28) and [`roots_P`](./SignSpectrum.lean#L35) give the spectra $\{3,3,0\}$ and $\{4,1,1\}$. [`difference`](./SignSpectrum.lean#L50) computes the entropy difference $\frac13\log(16/27)$. For $Z=M/\sqrt6$, [`equality`](./SignExample.lean#L47) proves equality with signed norms, while [`all_positive_fails`](./SignExample.lean#L52) gives a strict violation with all six positive norms.

## S3. Maximizers and repair

[`Paper.exact_mix`](./MixingBounds.lean#L19) proves the two-trace mixing bound including zero masses. [`Paper.tail_from_mix`](./PaperEntropy.lean#L32) gives the logarithmic tail. [`Paper.objective_from_mix`](./PaperEntropy.lean#L63) combines the finite mixture, the common marginal and the operator norm of the cost. [`Paper.probe_lower`](./ParameterRanges.lean#L17) covers every $0\le a\le 1/2$.

[`pair_data`](./CycleData.lean#L23) and [`six_data`](./CycleData.lean#L37) give the two choices of coefficient and cost matrices. In both choices the row and column matchings form a single cycle. [`pair_cycle`](./Orbits.lean#L27) counts the two parallel links separately, and [`hex_cycle`](./Orbits.lean#L33) handles the six off-diagonal entries.

### The invertibility flag

The compact singular value decompositions of the coefficients give [`CoefficientFrame.flagged_factorization`](./SVDFlag.lean#L35). The common dimension is the sum of the ranks by [`CoefficientFrame.frame_dimension`](./FrameSizes.lean#L36). Both frame Grams dominate $aI$ by [`CoefficientFrame.both_frames`](./SVDFlag.lean#L22). [`CoefficientFrame.inverse_bounds`](./SVDFlag.lean#L27) controls their left inverses. [`CoefficientFrame.invertible_on_ranges`](./SVDFlag.lean#L41) proves invertibility on the coefficient ranges when the blocks are invertible.

For estimates on the full spaces, [`CoefficientFrame.half_flag`](./FrameFactor.lean#L59) expresses the flagged map in terms of the frames. [`CoefficientFrame.flagged_lower`](./FlagFloor.lean#L69) gives the lower bounds used by [`OrthogonalMap.regular_flag`](./FlagRegular.lean#L38). [`OrthogonalMap.flag_uniform`](./FlagUniform.lean#L38) controls the error from removing the flags in [`IntegralProbe.full_error`](./UniformRegulation.lean#L39).

### The continuous regularized objective

The continuous problem has two kinds of integral. [`objective`](./IntegralScore.lean#L19) uses both orders of the Gram penalty with density $t^{-1-1/64}$ and one orientation of each probe. [`Ordering`](./ProbeOrdering.lean#L14) allows the row and column choices to be made independently, including on two parallel links. [`unit_weights`](./ProbeParameters.lean#L49) and [`scales`](./ProbeParameters.lean#L59) give $u^2+v^2=1$ and $u/v=e^{c/2}$. The triangular shear and the positive square root of the correlation matrix appear explicitly in [`row_form`](./ProbeProducts.lean#L32) and [`col_form`](./ProbeProducts.lean#L37). [`product_integral`](./ProbeIntegral.lean#L20) identifies integration against the product measure with the iterated integral weighted by $e^{-|c|}$.

### Phase variations for the integral objective

The full ordered penalty is the sum of [`link`](./PairIntegral.lean#L22) over the two matchings by [`penalty_link`](./LinkTotal.lean#L29). [`gradient`](./PenaltyGradient.lean#L19) is equation (T) with the half-line above one written using the reciprocal variable. Its integrability follows from [`step_norm`](./StepBound.lean#L26). This representation keeps both orientations of every link, including parallel links.

* [`uniform_curve`](./LinkIntegralVariation.lean#L28) bounds the symmetric difference from below throughout a compact interval of phase shifts. [`lower_on_interval`](./CurveInterval.lean#L23) and [`lower_integral`](./IntegralCurve.lean#L37) pass the resolvent estimate to [`link_variation`](./LinkIntegralVariation.lean#L60). [`band_variation`](./BandVariation.lean#L35) gives the two positive terms and the negative commutator term in the band inequality.
* [`row_lower`](./ShearGram.lean#L82), [`col_lower`](./ShearGram.lean#L86), [`adj_row_lower`](./ShearGram.lean#L92) and [`adj_col_lower`](./ShearGram.lean#L99) verify the Gram lower bounds in both directions. Convexity gives the finite-increment estimate [`full_mean`](./SupportedIncrement.lean#L46). It applies also at singular blocks. [`Flat.pair`](./ProbeMean.lean#L85) and [`Flat.adj_pair`](./ProbeMean.lean#L91) integrate the two-sign inequalities including the diagonal charges.
* [`Attains`](./FixedMaximum.lean#L23) expresses the homogeneous fixed-size maximum. [`budget_exists`](./FixedMaximum.lean#L43) chooses a bound independent of the block size from an upper bound on the maximum. [`Attains.pressure`](./FixedMaximum.lean#L58) controls both matchings. [`Pressure.phase`](./LinkPressure.lean#L41) applies that bound to Hermitian phase directions at an invertible tuple.

### Fixed-size extrema and common kernels

[`objective_cont`](./IntegralContinuity.lean#L86) and [`objective_scale`](./ContinuousScaleLaw.lean#L80) give continuity and homogeneity for the integral objective. [`attain_unit`](./ContinuousMaximum.lean#L33) chooses a maximizing tuple on the unit sphere.

* Vary one singular block in two opposite rank-one directions with amplitudes $\pm s$. Put $t=s^2$. The Schur complement [`IntegralProbe.schur_identity`](./SchurElimination.lean#L45) and [`IntegralProbe.emerging_bounds`](./EmergingValue.lean#L39) give the new small eigenvalue to within $O(t^2)$. [`IntegralProbe.schur_coefficient`](./SchurCoefficient.lean#L15) computes the coefficient of $t\log t$ in the entropy increment.
* [`IntegralProbe.window_gap`](./WindowGap.lean#L32) controls the positive spectral gap uniformly on the interval $[1/2,1]$ at the chosen maximizer. A mismatch of kernels gives a gain of at least $c\,t|\log t|$ by [`IntegralProbe.window_growth`](./WindowGrowth.lean#L18). [`IntegralProbe.rank_one_link`](./SchurLink.lean#L17) contradicts the linear bound in $t$. [`IntegralProbe.Pressure.row_null`](./KernelEquality.lean#L59) tests all rank-one directions, then all columns in the kernel. [`IntegralProbe.Attains.kernels`](./KernelRanks.lean#L40) gives equality of the two kernels on each link.
* [`SharedKernels.ranks`](./KernelRanks.lean#L47) propagates the common size around the alternating cycle. [`active_iso`](./ActiveSpace.lean#L41) and [`select_active`](./KernelRanks.lean#L62) select an isometry at each row and each column. [`Aligned.objective_eq`](./SpreadObjective.lean#L69) checks all terms of the objective under the matched embeddings. [`Attains.remove_kernels`](./KernelReduction.lean#L40) and [`invertible_max`](./ContinuousMaximum.lean#L41) preserve maximality, the objective value and unit mass.

### Uniform bounds and the resolvent formula

* [`pinch_entropy`](./ProbePinching.lean#L53) controls the entropy change of the two-copy pinching using the diagonal sign flip. [`row_gain_bound`](./ProbeMagnitude.lean#L27) and [`col_gain_bound`](./ProbeMagnitude.lean#L52) use opposite Grams to keep the probe estimate independent of block size. [`objective_close`](./RegulationSize.lean#L53) bounds the total regularization error. [`approximate_max`](./IntegralSupremum.lean#L76) gives invertible exact fixed-size maximizers within `exp(−M)` of the supremum over all block sizes.
* [`half_line`](./GradientWeight.lean#L53) unfolds the two contributions at reciprocal scales. [`gradient_half_line`](./UnfoldGradient.lean#L17) gives equation `T` on the entire positive half-line. [`green_integral`](./GreenHalfLine.lean#L18) substitutes `z = 1/s − 1` in the logarithm difference. [`green_fubini`](./GreenFubini.lean#L51) establishes integrability on the quadrant and interchanges its two integrations.
* [`parallel_integrable`](./ParallelIntegral.lean#L49) constructs the middle operator in `resM` by parallel sums. [`core_mono`](./ResolventCore.lean#L37) and [`core_growth`](./ResolventCore.lean#L44) give the two order estimates. [`gradient_resolvent`](./GradientResolvent.lean#L36) proves the integral identity against every positive test matrix, and [`local_kernel_bound`](./GradientResolvent.lean#L57) retains only the interval from a scale to twice that scale.

### From narrow bands to the operator bound

[`partition_bands`](./DisjointBands.lean#L38) groups the spectrum in disjoint intervals with successive endpoints in ratio `5/4`. [`compressed_kernel`](./CoreCompression.lean#L16) tests the compression of the middle operator on each of its positive eigenvectors, using the local resolvent bound. [`core_compressed_le`](./CoreCompression.lean#L48) uses the coarser resolvent lower bound `1/(4λ)`. [`kernel_profile`](./KernelProfile.lean#L52) gives the two regimes of the diagonal bound for the full kernel.

[`block_quadratic`](./SchurQuadratic.lean#L36) takes the square root of the positive kernel, so that expanding the squared norm bound gives the geometric means of the diagonal estimates. [`profile_mass`](./SchurMass.lean#L35) integrates these products. For `λ ≤ μ` the decaying majorant for the smaller scale is integrable all the way down to zero, so one bound covers both intervals below `μ`. [`decay_mass`](./SchurSeries.lean#L34) gives the exponent `1/128`. [`decay_row`](./SchurSeries.lean#L50) and [`schur_scalar`](./SchurTest.lean#L21) control the symmetric matrix by its geometric row sums. [`gradient_bound`](./GradientBound.lean#L25) is equation `Tbound`.

### Exponential tail and simultaneous repair

[`tau_bound`](./GradientSlab.lean#L51) tests `T` between `1/R` and `2/R`. [`green_eigen_lower`](./PositiveDirection.lean#L41) and [`log_eigen_lower`](./LogarithmicSlope.lean#L20) use the resolvent on the positive eigendirections of `E/R − D`. [`trace_log_lower`](./LogarithmicSlope.lean#L33) sums by Cauchy–Schwarz and keeps the denominator in multiplicative form, including when the positive part vanishes.

[`active_exact`](./PositiveSupport.lean#L48) and [`minorant`](./PositiveSupport.lean#L54) give the maximizing projection formula. [`trace_lipschitz`](./TraceEnvelope.lean#L21), [`tau_ac`](./TraceEnvelope.lean#L34) and [`tau_derivative`](./TraceEnvelope.lean#L43) justify differentiation with the projection fixed. [`integrate_slope`](./TailIntegration.lean#L28) integrates the inequality with an exponential factor, which also works where the trace is zero. [`IntegralProbe.exponential_tau`](./ExponentialTail.lean#L31) bounds $\operatorname{Tr}(E/R-D)_+$ exponentially in $R^{1/64}$. Multiplication by $R$ gives the tail bound in the paper. [`Attains.tails`](./MaximizerTail.lean#L40) applies its normalized version to both orientations of every link.

[`admissible_exists`](./AdmissibleScale.lean#L27) synchronizes `R = M²` with the two exponential remainders. [`repair_contraction`](./RepairTraceNorm.lean#L33) gives the factor `2/R` for the sum of trace norms. [`Paper.repair_trace_rate`](./TraceRepairRate.lean#L13) gives geometric convergence from zero for every $R>2$. [`repair_trace`](./TotalRepair.lean#L15) uses the positive fixed-point iteration and counts row and column terms separately, including parallel links. [`lift_total`](./TotalLift.lean#L15) uses the original polar unitaries and the square-root bound. [`samples_from_maxima`](./RepairedSequence.lean#L50) supplies the sequence of exact continuous maximizers and the comparable tuples required by Section S4.

[`IntegralProbe.Repair`](./RepairComparison.lean#L24) records the initial tuple, its gap from the supremum and its distance to the repaired tuple. The proof of [`IntegralProbe.Repair.maximizing`](./RepairOptimal.lean#L59) uses [`IntegralProbe.gap_after_repair`](./RepairGap.lean#L21) at a level chosen using these errors. In S4 the direction of variation also enters the choice of level.

## S4. Two-copy variations

[`IntegralProbe.smooth_split_error`](./LogarithmicError.lean#L194) bounds the truncation and binary sign terms separately. With $\ell=p^{128}$, the two scales are $(2+|\log \ell|)p^{126}$ and $p^{-2}h(\ell)$. [`IntegralProbe.smooth_seven_eighths`](./LogarithmicError.lean#L213) bounds their contribution by a constant times $\ell^{7/8}$ on a fixed ball.

The gradient controls a sum over all maps. Lemma S4 needs a bound for each probe separately. The second variation yields an integral of squared norms, from which we can retain any one of the nonnegative terms.

### Compatible directions and the cutoff

[`Regulation.Samples.LinkActions`](./LinkActions.lean#L19) allows non-Hermitian row and column operators. For $D_e=N_eY_e$, the other action $Y_eW_e$ differs by a rapidly decaying error. [`RowSupport.lift`](./LabelLifts.lean#L27), [`Respects.combine_act`](./LabelAction.lean#L41) and [`Respects.combine_adjAct`](./LabelAction.lean#L53) give the multiplication rules on the combined matrix.

[`IntegralProbe.Repair.paper_level`](./RepairOptimal.lean#L24) proves the eventual equality

$$
\ell=e^{-M}+\lVert Y-Y^0\rVert_2+\max_e\lVert N_eY_e-Y_eW_e\rVert_2
$$

for the sequence from S3. [`IntegralProbe.jointError`](./ChosenLevel.lean#L36) is its right side. [`IntegralProbe.choose_level`](./ChosenLevel.lean#L59) also covers initial gaps that decay faster than every inverse power of $M$ by taking the maximum with that gap. [`IntegralProbe.CutData.exact`](./ChosenLevel.lean#L91) removes the maximum under the bound $c_*-c_n<e^{-M}$.

The parameter in Lean is $p=\ell^{1/128}$. With $\alpha=1/64$, the mass is $O(p^{-2})$, the near-optimality gap is $O(p^{112})$, the first variation uses step $p^{64}$ and the two-copy variation uses step $p^{32}$. The relative log scale ranges from $-R_0$ to $R_0$, with $R_0=-16\log p$.

### Smoothing and the gradient

1. [`IntegralProbe.sign_eigenvalues`](./SignGramSpectrum.lean#L29) gives $2\ell$ and $2(1-\ell)$ for the two eigenvalues of the signed factor's Gram matrix. [`IntegralProbe.signed_mixture`](./SignGram.lean#L38) and [`IntegralProbe.sign_loss`](./SignLoss.lean#L24) bound the decrease of entropy gain. [`IntegralProbe.smoothed_functional`](./SmoothedFunctional.lean#L36) combines the flag, probes and truncated penalty. [`IntegralProbe.smooth_change`](./SignScore.lean#L53) bounds the smoothing error by a constant times the mass of the tuple times $p^{118}$. The adjusted cost in [`IntegralProbe.adjustedCost`](./IntegralCost.lean#L18) includes the scalar supremum and the terms from rescaling.
2. [`Imaginary.factorization`](./CoefficientFactors.lean#L37) expresses the combined matrix using two contractions and repeated blocks. [`Imaginary.ratio_bound`](./RatioBound.lean#L18) and [`Imaginary.inverse_ratio_bound`](./RatioBound.lean#L30) control the positive and negative moments for imaginary powers. [`Imaginary.scalar_lipschitz`](./DilationScalar.lean#L47) and [`Imaginary.singular_lipschitz`](./SingularLipschitz.lean#L30) use the Hermitian dilation. [`Imaginary.dilation_holder`](./DilationHolder.lean#L27) gives the dimension-independent Hölder estimate.
3. [`IntegralProbe.average_taylor`](./AverageDerivative.lean#L33) and [`IntegralProbe.smooth_derivative`](./SmoothFirstVariation.lean#L28) justify differentiation of the integral. [`IntegralProbe.smooth_change`](./SignScore.lean#L53) and [`IntegralProbe.smooth_lip`](./SmoothModulus.lean#L61) give [`IntegralProbe.uniform_objective`](./UniformObjective.lean#L24) on each fixed ball. At a repaired near maximizer, [`IntegralProbe.averaged_gradient_bound`](./AverageDerivative.lean#L62) gives [`IntegralProbe.SmoothProblem.gradient_norm`](./GradientNorm.lean#L21) by taking a step in a unit direction.

### Two uses of the first variation

The reference on a row is the sum of the two incident Grams, repeated on the used labels. The column reference uses the adjoint tuple. [`RelativeLog.edge_compare`](./ReferenceGrams.lean#L23) has factor $1/(1+M^2)$, with $x=M^{-2}$. [`RelativeLog.restricted`](./ReferenceGrams.lean#L19) extends this reference by zero off the coefficient range. [`CoefficientFrame.flag_gaps`](./FlagCoefficientGaps.lean#L79), [`IntegralProbe.probe_gaps`](./CoefficientGaps.lean#L105) and [`IntegralProbe.sign_gaps`](./CoefficientGaps.lean#L123) supply the gaps for the compact flag frames, the two probes and the signed pairs.

For all five components [`IntegralProbe.component_estimates`](./ComponentEstimates.lean#L111) proves [`IntegralProbe.AllEstimates`](./ComponentEstimates.lean#L44). Its constants precede the block dimension, scale and probe variables. In [`RelativeLog.Estimates`](./PaperComparison.lean#L26) the lower coefficient for both Grams is $b_1 M^{-2}\ell^3 e^{-|c|}$. The input scale is two for the original probes and one for the other components. [`RelativeLog.supported_norm`](./SupportSandwich.lean#L85) completes the null space with the reference itself. [`RelativeLog.range_log`](./RangeLog.lean#L62) inserts the reference logarithm, and [`RelativeLog.both_sides`](./PaperComparison.lean#L69) gives the two inequalities of (rel).

[`IntegralProbe.station_size`](./LogarithmicMoment.lean#L102) bounds the integrated factor using the first absolute moment of the probe density. The proof of [`IntegralProbe.active_logs`](./ActiveLogs.lean#L33) also needs a common bound over an abstract class of coefficient maps with arbitrarily small gaps. [`RelativeLog.uniform_row`](./RangeLog.lean#L88) and [`RelativeLog.uniform_col`](./RangeLog.lean#L101) use the range estimate when it fits that bound and the [`RelativeLog.weighted_log`](./WeightedLog.lean#L17) refinement otherwise. The latter keeps the coefficient logarithm separate. Neither estimate depends on a uniform lower eigenvalue of the input blocks.

[`IntegralProbe.first_row`](./FirstActions.lean#L21) and [`IntegralProbe.first_col`](./FirstActions.lean#L32) express the same gradient using left and right logarithms. [`IntegralProbe.left_replacement`](./FirstActions.lean#L44) estimates the error in replacing $YW$ by $D$. Subtracting gives [`IntegralProbe.SmoothProblem.station_norm`](./StationNorm.lean#L21) for the averaged adjoint of the residual $E_S=\mathcal L_S SD-S\Omega D$. Pairing the second expression with $D$ gives [`IntegralProbe.SmoothProblem.first_pair`](./SmoothStationarity.lean#L73).

### Varying two copies

[`trialTuple`](./TrialZero.lean#L31) puts $Y$ and $e^{s/2}Y$ on the diagonal, with $hD$ in the upper right corner. [`Shear.complement`](./TrialComplement.lean#L21), [`Shear.det_real`](./TrialDeterminant.lean#L38) and [`Shear.trial_log`](./TrialDeterminant.lean#L42) compute the determinant ratio in the logarithmic integral. [`Shear.integrate_fourth`](./TrialWeights.lean#L45) bounds the integrated fourth power. [`GainMap.flux_fourth`](./FourthGain.lean#L37) applies the estimate to a combined map and its blocks. [`IntegralProbe.UniformExpansion.integrate_profile`](./UniformExpansion.lean#L49) passes the expansion through the map integral. The common cutoff in both dimensions allows [`IntegralProbe.Directions.coefficient_bound`](./SecondCoefficient.lean#L29) to bound the second-order coefficient from below throughout the interval of scales.

### The signed spectral measure

[`IntegralProbe.Directions.omega`](./OmegaMeasure.lean#L23) is the average of the individual spectral measures minus the joint measure. [`IntegralProbe.measurable_spectral`](./SpectralBorel.lean#L44) handles dependence on the map. [`IntegralProbe.Directions.omega_integral`](./OmegaMeasure.lean#L26) evaluates the signed integral. The following computations use this same measure.

| Quantity | Lean proof |
| --- | --- |
| Total mass zero | [`IntegralProbe.Directions.mass_zero`](./MeasuredMoments.lean#L51) |
| First moment as the negative pairing of $D$ with the averaged residual after applying the adjoint | [`IntegralProbe.Directions.first_integral`](./MeasuredMoments.lean#L59) |
| Second moment as the negative integral of the square and the cross term | [`IntegralProbe.Directions.second_integral`](./MeasuredMoments.lean#L65) |
| Exponential moment of order $1/2$ against the total variation | [`IntegralProbe.Directions.expmoment`](./OmegaMeasure.lean#L37) |

[`CoefficientFrame.flagged_cancellation`](./SVDFlag.lean#L52), [`IntegralProbe.probe_cancellation`](./LabelCancellation.lean#L40) and [`IntegralProbe.signed_cancellation`](./LabelCancellation.lean#L65) give the cancellation identities on the coefficient ranges. [`IntegralProbe.coefficient_floors`](./CoefficientFloors.lean#L35) gives uniform lower bounds for the coefficient weights. The moment proof uses the corresponding Gram estimates in [`GainMap.Fit.cutoff_profile`](./CutoffProfile.lean#L24). [`SVDBasis.half_relative`](./HalfMoment.lean#L69), [`SVDBasis.half_error`](./HalfMoment.lean#L44) and [`SVDBasis.half_interpolation`](./HalfMoment.lean#L31) control the error in the negative moment. [`IntegralProbe.Directions.joint_half`](./SpectralSides.lean#L67) and [`IntegralProbe.Directions.block_half`](./SpectralSides.lean#L51) apply these bounds to the two parts of the measure.

### Integrating the relative scale

[`IntegralProbe.Directions.shift_integral`](./MeasuredMoments.lean#L75) bounds the integral of $k(z-s)$ from below, where $k(x)=x/(1-e^{-x})$ with $k(0)=1$. [`IntegralProbe.Directions.integrated_shifts`](./ShiftIntegration.lean#L35) and [`IntegralProbe.Directions.signed_shift_lower`](./ShiftIntegration.lean#L57) integrate this estimate in $s$. The constant from integrating $k(x)-x_+$ on the real line is $\pi^2/3$ by symmetry and [`integral_kernelTail_half`](./KernelConstant.lean#L41). It cancels by the zero mass. [`kernel_integral_half`](./HalfKernel.lean#L65) estimates the integral on the finite interval. [`IntegralProbe.Directions.signed_scale`](./SecondMomentBound.lean#L37) controls the remaining error using the half-exponential moment. Its factor $e^{-R_0/4}\ell^{-\alpha}=\ell^{1/64}$ still decays rapidly.

[`IntegralProbe.Directions.second_moment_lower`](./SecondMomentBound.lean#L56) now bounds the second moment from below. The stationarity estimate controls the cross term in that moment. [`IntegralProbe.SmoothProblem.residual_small`](./AveragedSquare.lean#L72) gives rapid decay of the integral of $\lVert E_S\rVert_2^2$. The probes have been divided by two to obtain contractions. [`IntegralProbe.row_square`](./ProbeSquare.lean#L31) and [`IntegralProbe.col_square`](./ProbeSquare.lean#L39) recover the original normalization with a factor of four. [`IntegralProbe.residual_probes`](./ResidualProbes.lean#L39) and [`IntegralProbe.Maximizing.probe`](./IntegralResidual.lean#L24) isolate the selected orientations.

[`IntegralProbe.Repair.probe`](./RepairOptimal.lean#L62) includes finiteness at each stage. [`IntegralProbe.Repair.uniform_probe`](./RepairOptimal.lean#L73) proves the uniform conclusion for families whose index sets may vary with the stage.

## S5. Frequency transport

For $P_{ef}(t)=A_e^{it}V_{ef}A_f^{-it}$, Lemma S5 controls the Hilbert–Schmidt norm of

$$
(N_eP_{ef}(t)-P_{ef}(t)N_f)A_f^{1/2}.
$$

The two off-diagonal blocks of the differentiated probe give both orientations. The Fourier transform in the other parameter then gives transport at every bounded frequency.

### Differentiation at the two-label probe

[`gram_path`](./ProbeGramPath.lean#L75) expands the Gram matrix in the parameter `r`. [`Controlled.gram`](./GramControl.lean#L21) bounds the two coefficients relative to the Gram matrix at zero. [`RelativeOrder`](./RelativeOrder.lean#L16) writes the normalized operator-norm bound as two inequalities in the positive semidefinite order. [`log_difference`](./LogDifferential.lean#L45) and [`resolvent_expansion`](./ResolventExpansion.lean#L17) yield [`differential_norm`](./LogRemainder.lean#L17) and [`log_remainder`](./LogRemainder.lean#L25) without a lower bound on the spectrum in the constants. [`twist_taylor`](./ShearTaylor.lean#L53) controls conjugation by the row shear. [`test_taylor`](./TestTaylor.lean#L36) applies both estimates to the actual probes.

[`entry_formula`](./BlockDerivative.lean#L24) evaluates a mixed matrix entry by a continuous divided difference. [`scaled_gap`](./LinkMultiplier.lean#L81) computes the translated log gap. [`row_derivative`](./RowDerivative.lean#L17) includes the shear correction in the upper right entry. [`col_factor_entry`](./PolarEntry.lean#L25) and [`col_derivative`](./ColumnDerivative.lean#L17) give the column kernel. [`derivatives`](./DerivativeTable.lean#L27) proves the right derivatives at zero in both orientations, and [`lower_adjoint`](./DerivativeTable.lean#L43) puts the lower block in the adjoint convention of `derivatives`. [`derivative_error`](./DerivativeTable.lean#L35) gives the uniform quadratic estimate for the same kernels.

### From the integrated probes to the derivative commutators

[`reduce_row`](./ReducedResidual.lean#L37) cancels the shear on the left, using equality of the two row actions. [`reduce_col`](./ReducedResidual.lean#L55) factors out the positive square root on the right. [`right_root_hs`](./RemoveShear.lean#L17) controls the inverse action directly by the lower Gram bound. [`tile_reduced`](./ResidualTiles.lean#L19) extracts the two corners of the transformed residual. The diagonal term containing `Ω` drops out in each corner. The calculation allows non-self-adjoint actions.

[`window_control`](./ProbeWindow.lean#L42) and [`gain_lower`](./ProbeWindow.lean#L31) bound the coefficients and inverse gains on `|c| ≤ L`. [`averaged_point`](./MixingPoint.lean#L37) combines the derivative remainder with [`weighted_tile`](./WeightedResidual.lean#L40). [`rect_square`](./WindowSquare.lean#L25) integrates on `[-L,L] × [δ,2δ]`. Applying [`window_cs`](./WindowCS.lean#L16) gives [`window_average`](./MixingAverage.lean#L33) with the factor `√((δ⁻¹)³)`. The exponents in [`choose_step`](./WindowPowers.lean#L37) and [`fast_average`](./FastAverage.lean#L15) are chosen after the window and the desired error order have been fixed.

[`probe_integrals`](./ChosenProbes.lean#L55) takes the row or column integral from Lemma S4 for the orientation in the objective. [`picked_comm`](./SmallCommutator.lean#L29) uses either off-diagonal block and [`window_orient`](./ChosenProbes.lean#L40) reflects the shift for the lower block. [`smallcomm`](./SmallCommutator.lean#L64) is the resulting rapid decay in `smallcomm` on every window of width `B log M` for positive integral `B`. Such widths are cofinal among the fixed positive multiples of `log M`.

### The scalar Fourier multipliers

The convention in [`transform`](./FourierBeta.lean#L16) uses angular frequency. [`sigmoid_substitution`](./LogisticFactors.lean#L55) applies the change of variables `y ↦ exp(y)/(1+exp(y))`. This combines the exponential substitution with the map from the positive half-line to the unit interval. [`shift_convolution`](./KernelConvolution.lean#L38) and [`psi_convolution`](./KernelConvolution.lean#L61) derive the two scalar convolution identities. [`shift_first`](./LogisticDerivative.lean#L36) differentiates under the integral and integrates by parts. [`first_second`](./LogisticDerivative.lean#L74) gives the convolution of two logistic densities.

[`transform_beta`](./FourierBeta.lean#L58) computes the two elementary transforms by Euler’s beta integral. [`transform_bell`](./EulerMultipliers.lean#L13) and [`transform_logistic`](./EulerMultipliers.lean#L26) apply the reflection formula, including the value at zero. [`transform_product`](./TransformProduct.lean#L26) proves the convolution rule by Fubini. [`psi_transform`](./FourierMultipliers.lean#L19) and [`second_transform`](./FourierMultipliers.lean#L24) are the two identities in `mult`. [`multipliers_lower`](./FourierMultipliers.lean#L48) gives a joint lower bound on every compact frequency interval. [`psi_decay`](./KernelRegularity.lean#L53) and [`second_decay`](./KernelRegularity.lean#L57) supply the exponential majorants for cutoff removal.

### Fourier transport and uniform estimates

[`chi`](./SmoothWindow.lean#L14) subtracts two translates of a fixed smooth transition. [`uniform_wave`](./WindowWaveBound.lean#L29) bounds the second derivative of the cutoff wave uniformly for bounded frequencies. [`fourierWeight`](./FourierWeights.lean#L21) chooses this derivative on rows and the wave itself on columns. [`test_parts`](./CutoffParts.lean#L32) integrates by parts twice on rows. [`cutoff_move`](./TranslatedFlow.lean#L49) applies the resulting identity in the two eigenbases. [`cutoff_bound`](./CutoffCommutator.lean#L32) bounds the truncated commutator by the derivative integral.

[`weightedV`](./LinkComparison.lean#L45) controls both signs of the half powers. [`cell_balance`](./MixedMoments.lean#L32) identifies the inverse ratio moment, and [`ratio_moment`](./RatioMoments.lean#L14) bounds the exponential of the absolute log gap. [`weighted_shift_sq`](./MixedMoments.lean#L42) sums over the mixed spectral coordinates. [`weighted_bracket`](./WeightedShift.lean#L64) handles the two actions, with the source action conjugated by the source square root. [`lostWeight_bound`](./WindowTails.lean#L21) and [`discarded_bound`](./FourierTransfer.lean#L18) control the lost integral by a multiple of `exp((1−L)/4)`. [`moderate_tail`](./LinkTailCost.lean#L30) bounds its coefficient independently of the window.

[`uncut_identity`](./UncutFlow.lean#L35) identifies the full Fourier integral with the multiplier times the propagator. [`transfer_bound`](./FourierTransfer.lean#L48) combines it with the truncated estimate. [`remove_windows`](./CutoffOrder.lean#L28) chooses a width for each desired power of the comparison scale. [`Maximizing.fourier_transport`](./FourierTransport.lean#L23) then uses the common lower bound on the scalar transforms. [`Maximizing.fourier_uniform`](./FourierTransport.lean#L42) proves simultaneous uniformity over actions and frequencies by arbitrary selections at successive stages.

[`IntegralProbe.Repair.uniform_transport`](./RepairOptimal.lean#L79) applies the uniform bound to the repair from S3. It allows all $|t|\le b$ at once, with actions satisfying the common bounds of [`Regulation.Samples.UniformActions`](./UniformActions.lean#L42).

### Uniformity in the dimension and the comparison scale

[`Bounds`](./ProbeStage.lean#L38) and [`Conclusions`](./ProbeStage.lean#L64) state the hypotheses and joint estimates for a single finite-dimensional instance. [`bracket_exists`](./ContinuousScale.lean#L28) puts a comparison scale between `M⁻³` and `M⁻²`. [`uniform_estimates`](./StageBounds.lean#L34) transfers both lemmas to all sufficiently large real `M` with a common accuracy requirement for all dimensions. In particular, for each fixed polynomial bound on the action norms and each desired error $M^{-q}$, a single initial tolerance $M^{-k}$ suffices for all the conclusions. [`Paper.real_scales`](./UniformScales.lean#L20) allows the index set of a family of tests to vary with real $M$.

## S6. A common basis

Remove a column link and root the resulting tree. Transport of a matrix along the tree solves all the compatibility equations except one. [`Bridge.loop`](./TransportRules.lean#L30) is the remaining endomorphism at the root. [`Regulation.Samples.single_pair`](./SingleCycle.lean#L13) and [`Regulation.Samples.single_hex`](./SingleCycle.lean#L27) give the two cases of [`Regulation.Samples.single`](./SingleCycle.lean#L59).

### Transport on a path and the two uses of the cycle

[`FrequencyPath`](./LinkPaths.lean#L27) records a path of a fixed length. Every edge has its own bounded sequence of real frequencies. [`reverse`](./LinkPaths.lean#L43) and [`shift`](./LinkPaths.lean#L56) reverse a path and shift all frequencies by a common amount. [`FrequencyPath.pathest`](./PathNorms.lean#L36) proves both operator norm estimates by multiplying the relative factors.

[`Compatible.representatives`](./ActionRepresentatives.lean#L32) selects the row and column actions, preserving the chosen source action exactly. [`step_action`](./PathTransport.lean#L18) invokes the Fourier transport lemma. [`FrequencyPath.transport`](./PathTransport.lean#L41) composes these weighted identities and [`FrequencyPath.action`](./PathTransport.lean#L57) gives the estimate on a path. [`FrequencyPath.loopcomm`](./FrequencyLoops.lean#L19) uses the single closing equation first with its own matrix and then with the first loop as the action. This works at any root and for independently varying bounded frequencies. [`FrequencyPath.shifted_inverse`](./FrequencyLoops.lean#L29) supplies the second loop used in the trace argument.

### Commutation with the square root

[`loop_formula`](./LoopTrace.lean#L51) expands the trace of the commutator with the reversed and shifted loop. [`FrequencyPath.trace_fast`](./LoopBounds.lean#L19) applies the two-loop result and the complex Cauchy–Schwarz inequality. [`deriv_series`](./LoopSeries.lean#L20) differentiates the finite spectral sum. [`weighted_log_sq`](./LogSquare.lean#L30) and [`second_weight`](./LoopCurvature.lean#L22) bound the second derivative by two inverse moments. [`FrequencyPath.cross_term`](./LoopBounds.lean#L30) controls each moment by the path estimate, independently of the shift.

[`taylor_step`](./TaylorStep.lean#L11) bounds the first derivative using a positive step and the curvature bound. [`first_sign`](./LoopSign.lean#L20) gives its signed spectral expansion, and [`first_lower`](./LoopSign.lean#L32) bounds four times the square of the Hilbert–Schmidt commutator by its norm. [`FrequencyPath.commroot`](./LoopRoot.lean#L23) applies these estimates with every even inverse power of `M` as step size.

### Local bases and the truncated log gap

[`cut_tree`](./CutCycle.lean#L87) constructs the zero-frequency paths for the pair and the hexagon. [`cut_factor`](./TreeGauge.lean#L59) makes the polar unitaries equal to the identity on all but the omitted bipartite edge. [`factor`](./TreeGauge.lean#L69) gives the transformed matrices. [`closing_path`](./TreeGauge.lean#L34) realizes the remaining unitary by the zero-frequency cycle. [`mixed_path`](./GlobalComm.lean#L22) follows a path at the common frequency and returns at zero frequency. [`globalcomm`](./GlobalComm.lean#L51) applies square-root commutation to both kinds of loop at every vertex. [`globalcomp`](./GlobalComparison.lean#L36) gives both Gram comparisons with exponent $2$ for the pair and $10$ for the hexagon.

[`flow_diag`](./TreeSpectral.lean#L37) identifies the eigenvalues in the chosen coordinates. [`integral_oscillation`](./Oscillation.lean#L25) evaluates the exact integral on `[−1,1]` as $4(1-\sin v/v)$ away from zero. [`oscillation_at_zero`](./OscillationEndpoints.lean#L26) gives the limit $2/3$ after division by $v^2$, and [`oscillation_at_infinity`](./OscillationEndpoints.lean#L41) gives the limit $4$ at infinity. [`truncated_gap`](./TruncatedGap.lean#L46) proves the lower bound with constant `1/6`. [`integrated_gap`](./LogEnergy.lean#L44) sums this estimate over the spectral coordinates. [`logbins`](./LogBins.lean#L23) passes from arbitrary frequency selections to one rapid majorant for the integral.

### Trace norm commutation and one translation for all blocks

[`rootRatio_tanh`](./RootRatio.lean#L15) identifies the relative gap with $\tanh(\log(x/y)/4)$. [`rootRatio_gap`](./RootRatio.lean#L41) bounds its square by the truncated log gap. [`factor_gap`](./RelativeGap.lean#L20) factors the commutator as the sum of the left and right actions of the root on a single relative gap matrix. [`gap_hs`](./RelativeGap.lean#L32) and [`traceNorm_product`](./TracePair.lean#L14) give [`tracecomm`](./TraceCommutation.lean#L22). For the closing unitary, [`weighted_log_gap`](./LogRatioIdentities.lean#L11) gives

$$
(x+y)\min\{1,\log^2(x/y)\}\le 32(\sqrt x-\sqrt y)^2.
$$

[`logEnergy_pair`](./LogRatioIdentities.lean#L20) sums this inequality with weights given by the squared moduli of the matrix entries. [`Regulation.Samples.TreeFrame.weighted_logbins`](./TraceCommutation.lean#L34) uses the two products of the closing unitary with the base root.

[`floorShift_mean`](./GridMean.lean#L44) integrates the translated floor function. [`grid_probability`](./GridSplit.lean#L64) proves the exact separation probability for an offset uniform in the half-open unit interval, scaled by the grid width. [`grid_expectation`](./GridCut.lean#L47) gives the expected squared Hilbert–Schmidt loss. [`grid_log_bound`](./GridSelect.lean#L17) and [`grid_comm_bound`](./GridSelect.lean#L30) apply Cauchy–Schwarz to the two kinds of estimates used for successive partitions. [`grid_select`](./GridSelect.lean#L43) selects a common offset by summing all losses before taking the mean. [`translation`](./RootTranslation.lean#L60) uses the mesh `1/M` with all roots and both unitary tests.

### The weighted trace

[`rootGrid_square`](./RootGrid.lean#L49) and [`partition_square`](./PartitionOrder.lean#L34) compare the squared lower-endpoint weight with the square of the original root. [`cut_square`](./PinchOrder.lean#L49) proves the compressed square inequality. [`right`](./SquareComparison.lean#L39) and [`left`](./SquareComparison.lean#L53) transfer errors to the other roots. [`scaled_norm`](./PinchInverse.lean#L57) controls the operator norm after division by the weight. [`compressed`](./CompressedCycle.lean#L21) collects the bounds for this partition.

[`weighted_cyclic`](./WeightedTrace.lean#L18) proves cyclicity for matrices commuting with the weight. [`weighted_one_trace`](./WeightedAbsolute.lean#L22) identifies the weighted trace of the modulus, and [`weighted_interpolation`](./WeightedTrace.lean#L59) controls the squared weighted two-norm. [`scaled_comm`](./WeightedInterpolation.lean#L22) cancels the two inverse factors in the first commutator. [`trace_transfer`](./TraceTransfer.lean#L28) controls the change under pinching. [`ZV`](./LogPartition.lean#L63) treats the mixed commutator. [`defect_identity`](./PinchDefect.lean#L17) and [`adjoint_defect`](./PinchDefect.lean#L34) are exact identities from orthogonality of the retained and discarded entries. [`normal`](./PartitionCommutators.lean#L46) uses them to control the commutator with the adjoint. [`family`](./CentralFamily.lean#L42) assembles the scaled roots with the real and imaginary parts of the compressed polar unitary.

### Successive refinements and the final change of basis

[`refine_grid`](./RefineGrid.lean#L30) chooses an offset inside the existing blocks. [`step`](./Midpoints.lean#L32) keeps earlier rounded matrices fixed and compresses the remaining family. [`successive`](./Successive.lean#L31) iterates this over the finite list of observables. [`joint`](./Successive.lean#L56) diagonalizes the resulting commuting family with the original weight. Given a common polynomial degree `d`, [`CentralFamily.common_basis`](./CommonBasis.lean#L37) takes the mesh of degree `d + 3`. [`product_limit`](./MeshProduct.lean#L41) accounts for the loss of a polynomial factor on products. [`assemble_product`](./AssemblePolar.lean#L39) recombines the real and imaginary parts. [`diagonal_edges`](./DiagonalEdges.lean#L21) uses the extra factor on the closing edge alone. [`diagonal_gauge`](./DiagonalGauge.lean#L20) absorbs the common basis into the row and column unitaries.

### Equality of the two regularized values

[`direct_objective`](./ObjectiveDirect.lean#L19) decomposes a diagonal tuple into scalar objectives, including zero entries. [`direct_penalty`](./PenaltyDirect.lean#L47) and [`direct_pair`](./ProbeDirect.lean#L36) exchange finite sums with the integrals. [`direct_upper`](./ObjectiveDirect.lean#L42) applies the scalar maximum to each entry by homogeneity. [`IntegralProbe.objective_convergence`](./ObjectiveLimit.lean#L39) uses [`IntegralProbe.uniform_objective`](./UniformObjective.lean#L24) on a fixed ball as the matrix sizes vary. [`Repair.changed`](./RepairLimits.lean#L33) transfers the two limits from the original maximizers through the repair and matched coordinate changes. [`Repair.le_scalar`](./ContinuousScalar.lean#L19) takes the limit of the diagonal upper bounds. [`best_eq_fixed`](./ContinuousScalar.lean#L32) combines this with the inclusion of size one in the supremum.

### Uniform approximation and removal of both parameters

[`OrthogonalMap.flag_inner_combine`](./FlagOverlap.lean#L49) computes the overlap with the common-flag embedding. [`OrthogonalMap.flag_distance`](./FlagDistance.lean#L40) gives the distance bound $\sqrt{2a}$. [`OrthogonalMap.flag_uniform`](./FlagUniform.lean#L38) compares conditional entropies with the same untouched marginal. [`Paper.common_state`](./PaperContinuity.lean#L54) uses the normalized positive and negative parts of the difference. Applying [`Paper.binary_conditional`](./PaperContinuity.lean#L38) to the two decompositions gives [`Paper.conditional_continuity`](./PaperContinuity.lean#L96) with the factor $2(1+\delta)$ multiplying the binary entropy in nats. [`full_error`](./UniformRegulation.lean#L39) includes the two continuous regularizers, the zero tuple and the homogeneous mass factor.

[`delta`](./UniformDelta.lean#L22) is the supremum over unit tuples of every finite square size. [`delta_bounds`](./UniformDelta.lean#L38) and [`totalError_limit`](./UniformRegulation.lean#L21) control it jointly as both parameters tend to zero. [`scalar_error`](./ScalarError.lean#L37) applies this bound at the given tuple and at the size-one maximum. [`remove_regulation`](./RemoveRegulation.lean#L20) takes the joint limit. [`rectangular`](./RemoveRegulation.lean#L43) pads arbitrary rectangular blocks. [`two_block`](./CycleClosure.lean#L11) and [`six_block`](./CycleClosure.lean#L18) supply the two choices of coefficient map, cost and cycle from Lemma S1.

## Main results

[`strong_eligible`](./TwoRow.lean#L42) combines the two rank conditions. [`strong_at`](./MainResults.lean#L15) gives the equivalent formulation for a fixed marginal and arbitrary correlated extensions. All entropy and rate expressions use natural logarithms.

| Statement | Lean declaration |
| --- | --- |
| Theorem 1 for all joint states | [`strong_eligible`](./TwoRow.lean#L42), [`strong_rank_two`](./RankBranches.lean#L17), [`strong_upper_two`](./TwoRow.lean#L31) |
| Corollary 2 for either channel condition | [`corollary_two`](./MainResults.lean#L93) |
| Corollary 3 for either condition on the state | [`corollary_three`](./MainResults.lean#L99) |
| Corollary 4 for products and correlated states | [`corollary_four`](./MainResults.lean#L104), [`corollary_four_correlated`](./MainResults.lean#L109) |
| Corollary 5 on the support of a given average input | [`corollary_five_local`](./MainResults.lean#L126), [`fixed_with_mutual`](./MainResults.lean#L114) |
| Corollary 5 for all averages and all finite block lengths | [`corollary_five_fixed`](./MainResults.lean#L133), [`eligible_block_chi`](./MainResults.lean#L139) |
| Corollary 5 for Holevo information and classical capacity | [`corollary_five`](./MainResults.lean#L146) |
| Lemma S1 for two blocks and six blocks | [`two_block`](./CycleClosure.lean#L11), [`six_block`](./CycleClosure.lean#L18), [`two_block_matrix`](./CycleClosure.lean#L24), [`six_block_matrix`](./SixMatrix.lean#L11) |

### From Schmidt supports to channel additivity

[`failure_iff_entangled`](./EntangledWitness.lean#L31) uses a pure minimizer and the bound on separable inputs. [`schmidt_expansion`](./SchmidtExpansion.lean#L52) chooses a Schmidt decomposition with positive coefficients. [`SchmidtExpansion.lift`](./SchmidtImages.lean#L16) applies the two isometries. [`SchmidtExpansion.images`](./SchmidtImages.lean#L36) identifies the resulting marginal supports in [`lifted_schmidt_supports`](./PureDilation.lean#L31).

[`pure_support_criterion`](./SchmidtBounds.lean#L16) applies Theorem 1 when either of the two image supports passes a rank test. The entropy across the output–environment cut is the output entropy. [`minimum_le_lift_formation`](./PureDilation.lean#L15) pulls each pure vector of a marginal decomposition back to an input of the channel. This gives the two minimum output entropy lower bounds. [`minimum_by_supports`](./SchmidtBounds.lean#L59) combines the resulting estimate with [`Smin_product_le`](./Inputs.lean#L72).

[`maxOutputRank_attained`](./RankMaxima.lean#L72) and [`maxOutputRank_image`](./RankMaxima.lean#L86) express the channel hypothesis in terms of the maximum Schmidt rank in the image. [`necessary_ranks`](./SchmidtBounds.lean#L34) applies the support criterion in both orders. [`previous_strong`](./ConsequencesOfRanks.lean#L29) and [`previous_communication`](./ConsequencesOfRanks.lean#L39) recover sufficient conditions using a small local dimension or a row and a column.

### Necessary conditions for a violation

| Conclusion | Lean declaration |
| --- | --- |
| Equal Schmidt support dimensions, lower bound of three and both image tests | [`pure_witness`](./WitnessResults.lean#L15) |
| Mixed inputs must have Schmidt number at least three | [`schmidt_number_bound`](./RankBranches.lean#L21), [`mixed_witness`](./WitnessResults.lean#L26) |
| The two marginal supports of any violating input | [`witness_supports`](./WitnessResults.lean#L30) |
| Lower bounds for both input, output and environment dimensions, and both Choi ranks | [`counterexample_dimensions`](./WitnessResults.lean#L42), [`counterexample_choi`](./WitnessResults.lean#L52) |
| At least two input qubits and two output qubits per channel | [`LargeDilation.qubits`](./Counterexamples.lean#L72) |
| Full input support for a qutrit and an invertible matrix in the three-qutrit case | [`qutrit_witness`](./WitnessResults.lean#L64), [`qutrit_invertible`](./WitnessResults.lean#L85) |

## Qutrit examples

The two states are normalized projections onto the ranges of [`first`](./QutritFrames.lean#L50) and [`second`](./QutritFrames.lean#L52). The columns are indexed from zero. The second frame orders its columns as $K_{12},K_{13},K_{23}$.

| Property | Identity and upper triangular matrix | Scaled alternating matrices |
| --- | --- | --- |
| Orthonormality | [`first_orthogonal`](./QutritFrames.lean#L37) | [`second_orthogonal`](./QutritFrames.lean#L44) |
| Joint rank and maximum Schmidt rank | $(2,3)$ in [`first_pair`](./QutritIndependence.lean#L79) | $(3,2)$ in [`second_pair`](./QutritIndependence.lean#L88) |
| Both local supports are full | [`first_local`](./QutritIndependence.lean#L29) | [`second_local`](./QutritIndependence.lean#L63) |
| Negative partial transposes | [`schur_diagonals`](./FirstNPT.lean#L36), [`first_npt`](./FirstNPT.lean#L115) | [`second_minor`](./SecondNPT.lean#L30), [`second_complement_minor`](./SecondNPT.lean#L38) |
| Neither channel is entanglement breaking | [`first_not_breaking`](./FirstNPT.lean#L132) | [`second_not_breaking`](./SecondNPT.lean#L66) |
| Full trace norm on a pair of environment outputs | $(1+\sqrt{5})/3$ in [`first_distance`](./QutritNoise.lean#L39) | $9/5$ in [`second_distance`](./QutritNoise.lean#L56) |

* [`independence`](./QutritIndependence.lean#L97) proves the two strict separations. [`second_space`](./QutritSpaces.lean#L34) identifies the whole second image as the scaled alternating space. Its nonzero members have [`constant_rank`](./QutritSpaces.lean#L47). A three-dimensional row and column space contains a [`cross_rank_one`](./CrossWitness.lean#L24) witness, yielding [`second_no_cross`](./QutritIndependence.lean#L94).
* Before scaling, [`equal_weights`](./UnfilteredEntropy.lean#L35) and [`unfiltered_entropy`](./UnfilteredEntropy.lean#L53) give the weight $1/2$ for each nonzero squared Schmidt coefficient and entropy $\log 2$. The diagonal entries in [`second_left`](./QutritMarginals.lean#L67) give $h(1/5)$ and $h(1/10)$ for the first two columns after scaling. [`filtered_strict`](./FilteredEntropy.lean#L27) proves strict inequality.
* [`not_breaking_of_npt`](./BreakingTest.lean#L67) uses a maximally entangled input with an untouched reference. [`entangled_outputs`](./QutritExamples.lean#L35) establishes entanglement of all four normalized Choi outputs. [`first_environment_spectrum`](./QutritNoise.lean#L25) counts the eigenvalues with multiplicity. [`noise_exclusion`](./EnvironmentDiameter.lean#L39) puts each full-input diameter above one.
* [`minimum_equalities`](./QutritExamples.lean#L18) and [`communication_equalities`](./QutritExamples.lean#L24) apply to every partner channel.

[`Qutrit.example_ranks`](./NumericalPairs.lean#L24) and [`Qutrit.channel_maxima`](./NumericalPairs.lean#L29) give the numerical ranks for the two states and channels. [`Qutrit.triangular_schur`](./FirstNPT.lean#L77) supplies the Schur complement calculation in both tests of the first example. [`Qutrit.strict_extension`](./StrictExtension.lean#L26) covers all positive diagonal scalings of the three-dimensional alternating space. [`Qutrit.scaledSpace_state`](./StrictExtension.lean#L17) constructs a state with that support.

## Asymptotic statements

The finite-copy proofs [`peel_many`](./Peeling.lean#L72) and [`StrongChannel.blockChi_add_tail`](./Capacity.lean#L49) allow an arbitrary extra factor. They apply the single-copy hypothesis to one factor at a time. No rank bound is needed on a tensor power.

For a correlated extension, [`blockEF_correlated`](./Peeling.lean#L89) bounds the formation entropy below by $n E_F(\rho)$ plus the formation entropy of the second marginal's $n$ copies. [`EC_correlated`](./EntanglementCost.lean#L97) passes to the limit. For a product, [`blockEF_add`](./Peeling.lean#L109) gives equality, [`EC_add`](./EntanglementCost.lean#L49) takes the limit, and [`EC_single`](./EntanglementCost.lean#L94) uses a one-dimensional partner. [`cost_product_of_eligible`](./ConsequencesOfRanks.lean#L49) deduces the product-of-marginals comparison under either rank condition. A [separate proof](./MarginalCost.md) of [`cost_product`](./CostProduct.lean#L20) treats arbitrary marginals.

For communication, [`msw_parallel`](./Parallel.lean#L97) and [`fixedChi_strong`](./Parallel.lean#L119) give the fixed-average bound with the mutual information subtracted. [`StrongChannel.chi_add`](./ChiAdditivity.lean#L41) optimizes the upper bound and uses product ensembles for the reverse inequality. [`StrongChannel.capacity_add`](./Capacity.lean#L89) applies the coding theorem to the finite-length identity, and [`capacity_unit_partner`](./Capacity.lean#L120) handles the one-dimensional channel.

[`EC`](./Powers.lean#L103) denotes the regularized entanglement of formation. The [operational preparation proof](./OperationalCost.md) establishes the formula of Hayden, Horodecki and Terhal. [`Preparation.operational_limit`](./PreparationLimit.lean#L54) proves the limit for LOCC preparation with vanishing trace error. [`Preparation.singlet_least`](./SingletCost.lean#L51) and [`Preparation.singlet_nats`](./SingletCost.lean#L63) give the equivalent singlet rate with Bures error and the conversion from ebits. [`corollary_four_operational`](./OperationalResults.lean#L17) and [`corollary_four_correlated_operational`](./OperationalResults.lean#L26) apply this identification to both parts of Corollary 4.

[`capacity`](./Capacity.lean#L22) uses Lean-QIT's operational definition of unassisted classical capacity. The [HSW theorem](https://github.com/QuAIR/Lean-QIT/blob/8a931d4bda61ba503cfc0728704cfef5dedf2cff/QIT/Coding/Classical/HSWLimit.lean#L524) supplies the coding theorem and converse. The conversion from bits to nats multiplies by $\log 2$.

## Further proof details

* [Two-row entropy compression](./TwoRowProof.md) gives the proof used for small local supports in S2.
* [Finite approximations](./FiniteApproximations.md) collects auxiliary estimates for finite families. The scalar reductions of Lemma S1 use the integral objective in S3–S6.

[Build and verification commands](../README.md#verification) · [Inspect assumptions](../verification/Axioms.lean)
