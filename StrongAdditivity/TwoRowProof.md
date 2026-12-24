# Two-row entropy compression

[Proof guide](./README.md#small-local-dimensions) · [Paper index](./PaperIndex.md)

[`two_row_compression`](./TwoRow.lean#L13) is the entropy inequality for two rows used in [`small_of_compression`](./SmallReduction.lean#L70). The proof below derives it for rectangular blocks and an arbitrary finite set of columns.

## Rigidity along a reflected line

[`line_equality`](./PencilRigidity.lean#L75) concerns two Hermitian pencils $A+zB$ and $C+zD$ with $C,D$ positive semidefinite. The conditions [`Touch`](./RealContact.lean#L50) are imposed in both directions. They require identical quadratic traces and a real quadratic majorant for the difference of entropy sums, with contact at the base matrix. The theorem proves equality for every real $z$.

* [`trace_poly`](./PolynomialSpectrum.lean#L72) identifies polynomial sums over the roots of the characteristic polynomial. [`sum_limit`](./SpectrumLimit.lean#L35) and [`diff_sum`](./SpectralAnalytic.lean#L52) prove continuity and holomorphic dependence under scalar hypotheses on a neighborhood of the spectrum. Eigenvalues are counted with multiplicity.
* [`liftTrace_support`](./SpectralMinorant.lean#L29) constructs a local holomorphic minorant of a regularization of the spectral sum. [`max_boundary_limit`](./LiftMaximum.lean#L61) removes the regularization by compactness. [`pencil_max`](./PencilMaximum.lean#L67) applies this comparison to the two pencils in the upper half-plane.
* [`cluster`](./ZeroCluster.lean#L58) bounds the small eigenvalues by a constant times the size of the perturbation. [`trace_model`](./TraceModel.lean#L88) gives the two expansions with a logarithmic remainder. [`Touch.slope`](./RealContact.lean#L67) recovers the linear coefficient from the real inequality.
* [`half_plane_equality`](./BoundaryEquality.lean#L46) compares with a Poisson kernel outside a small disk at any proposed point of strict inequality. The logarithmic barrier controls the outer semicircle. The estimate along the positive imaginary axis then rules out strict inequality.

This entropy argument is used for the reflection step in the two-column problem. For the reflection argument in the Schatten norm problem, see [Vuong](https://doi.org/10.5281/zenodo.25179211).

## Reduction to two scalar columns with an auxiliary matrix

[`binary_bound`](./BinaryBound.lean#L14) transfers any [`ScalarBound`](./ScalarGrid.lean#L18) to four rectangular blocks $X_{ij}$ and an arbitrary positive semidefinite matrix $V$ on the row space. For $g(A)=\operatorname{Tr}(A\log A)$ the objective is

$$
g(XX^*+V)-g(V)-\sum_{i,j}g(X_{ij}X_{ij}^*).
$$

The linear upper bound charges the four squared Hilbert–Schmidt norms and the traces of the two diagonal blocks of $V$. The coefficients can have either sign. This is the scalar testing step of [Adesso and Fang, Appendix C](https://arxiv.org/abs/2612.26557v1).

* [`positive_peak`](./BinaryPeak.lean#L72) obtains a normalized maximizer at a fixed square block size if a violation exists. [`aligned_peak`](./BinaryPolar.lean#L81) arranges for the four polar factors to be diagonal and the auxiliary amplitude to be positive semidefinite.
* [`common_equality`](./CommonPencil.lean#L78) applies the rigidity theorem to Hermitian dilations. [`optimal_add`](./PositiveParts.lean#L64) proves that maximizers with common polar factors can be added. Positivity prevents cancellation to zero.
* [`pinch`](./OptimalPinch.lean#L14) adds conjugates by coordinate sign changes. After all coordinates have been treated, [`positive_diagonal`](./OptimalPinch.lean#L39) and [`ScalarBound.assembled`](./ScalarGrid.lean#L67) reduce the objective to a sum of scalar objectives. [`scalar_square`](./ScalarDominates.lean#L29) inserts the square root of $V$. Isometric embeddings preserve the charges and entropy terms for rectangular blocks.

## Scalar curvature with a prescribed auxiliary diagonal

The real coordinates in [`Q`](./BlochPlane.lean#L12) are the trace, twice the off-diagonal entry, and the difference of diagonal entries. We keep the two diagonal entries of the auxiliary matrix as variables and optimize only over its off-diagonal entry. The input matrix is the sum of two real column Grams and $\delta I$ with $\delta>0$.

* Write $a>b>0$ for the eigenvalues and $L=(a-b)/(\log a-\log b)$. [`correction_mono`](./MeanSlope.lean#L54) proves that $(L^2-ab)/(a+b-2L)$ is increasing in each eigenvalue. The proof factors the derivative and uses [`rem_nonneg`](./MeanRemainder.lean#L79). The fourth derivative of the remainder is $e^t(t^2+4t-2+2e^{-2t})\geq 0$, and its first four Taylor coefficients vanish.
* This yields [`omega_difference`](./QubitComparison.lean#L62) when the two matrix logarithms have the same off-diagonal entry. [`response_bound`](./LogResponse.lean#L46) gives the dual quadratic bound. [`column_bound`](./ColumnSquares.lean#L51) completes squares for a single column. Adding the two columns gives [`hessian_bound`](./TableHessian.lean#L30).
* [`Moves.grad`](./LogGradient.lean#L52) and [`velocity_moves`](./ColumnDerivatives.lean#L44) compute the derivatives of the logarithm and square-root amplitudes. [`Path.variation`](./StationaryPath.lean#L34) and [`Path.curvature`](./StationaryPath.lean#L43) give the first variation and the curvature bound along affine changes of the six masses. [`slope_le`](./MonotoneSlope.lean#L59) permits singular increments, and [`slope_strict`](./AuxiliarySlope.lean#L32) gives strict decrease at a stationary point for a positive definite increment.

## Concavity, separation and the two-column inequality

[`optimum`](./ScalarEnvelope.lean#L9) fixes the two auxiliary diagonal entries and maximizes the trace difference on the closed interval of feasible nonnegative off-diagonal entries. [`cont_envelope`](./ScalarEnvelope.lean#L31) proves continuity after rescaling that interval to $[0,1]$.

* [`gap_anti`](./GapCalculus.lean#L33) makes the logarithmic difference nonincreasing. [`surplus_max`](./GapCalculus.lean#L45) identifies a stationary point as a global maximizer. [`gap_root`](./GapRoot.lean#L58) compares the two endpoints in the positive definite regularization, including the case of equal diagonal entries.
* [`local_stationary`](./LocalStationary.lean#L29) constructs a differentiable local choice by the implicit function theorem. [`envelope_jet`](./EnvelopeJet.lean#L16) controls the second derivative of the optimized value. [`concave_envelope`](./EnvelopeConcavity.lean#L54) takes the limit in all six masses and the regularization at once. [`envelope_scale`](./EnvelopeScale.lean#L20) proves positive homogeneity.
* [`picture_values`](./QubitSpectrum.lean#L46) and [`spread_order`](./SpreadOrder.lean#L38) compare the spectra after phase alignment. [`scalar_envelope`](./QubitPhases.lean#L79) covers arbitrary complex scalar amplitudes. [`separate_upper`](./EnvelopeSeparation.lean#L35) separates each point above the closed hypograph by a linear bound, and [`priced`](./EnvelopePrice.lean#L29) supplies its six coefficients.
* [`binary_increment`](./BinaryIncrement.lean#L26) is the resulting two-column inequality for any auxiliary positive semidefinite matrix. [`binary_initial`](./BinaryIncrement.lean#L43) takes zero auxiliary mass. [`binary_stationary`](./BinaryIncrement.lean#L34) applies when the auxiliary and total qubit logarithms have the same off-diagonal entry.

## Arbitrarily many columns

[`all_columns`](./AllColumns.lean#L32) proves compression for two block rows and any finite number of columns. The passage to many columns uses the reduction in [Adesso and Fang, Appendix B](https://arxiv.org/abs/2612.26557v1), with a local perturbation in three real coordinates.

* For each column, retain its Gram matrix, the real qubit formed from its two block norms, and the within-cell entropy correction. [`defect`](./CompressionDefect.lean#L16) is homogeneous of degree one in the column weights. [`defect_midpoint`](./CompressionDefect.lean#L35) proves convexity at midpoints for fixed qubit data.
* [`attain`](./SimplexPeak.lean#L48) normalizes a hypothetical violation. If the bound holds on every proper face, [`Peak.independent`](./PeakIndependence.lean#L18) proves injectivity of the linear qubit map. Its three-dimensional codomain leaves at most three columns.
* In the three-column case, [`log_level`](./KappaFiber.lean#L16) varies the diagonal difference while fixing the trace and the off-diagonal entry of the logarithm. [`cut_level`](./ThreeWeights.lean#L33) rescales the new weights until the remainder lies on a proper face. [`face_remove`](./FaceEstimate.lean#L53) then applies the stationary two-column bound. The remaining weight has strictly smaller mass, which contradicts maximality in [`simplex_bound`](./ThreeReduction.lean#L21).
* [`defect_nonpos`](./AllColumns.lean#L15) inducts over the number of columns. [`root_entropy`](./RootSpectrum.lean#L40) and [`table_offset`](./VectorTable.lean#L34) identify the two terms of the compressed entropy. [`two_row_compression`](./TwoRow.lean#L13) completes the inequality. Together with the six-block bound it gives [`upper_two_pure`](./TwoRow.lean#L24) and the mixed-state conclusion [`strong_upper_two`](./TwoRow.lean#L31).
