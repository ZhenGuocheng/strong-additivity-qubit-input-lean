# Operational entanglement cost

[Asymptotic statements](./README.md#asymptotic-statements) · [Paper index](./PaperIndex.md) · [Product of marginals](./MarginalCost.md)

The [formula used before Corollary 4](https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex#L351) is the preparation theorem of [Hayden, Horodecki and Terhal, equations (6) and (7)](https://arxiv.org/pdf/quant-ph/0008134#page=2). The three quantities in the following equality are defined independently.

$$
(\log 2)\,E_{\mathrm{singlet}}(\rho)
= E_{\mathrm{op}}(\rho)
= \lim_{n\to\infty}\frac{E_F(\rho^{\otimes n})}{n}.
$$

| Quantity | Unit | Definition | Identification |
| --- | --- | --- | --- |
| Infimum of singlet rates with Bures error | ebits per copy | [`Preparation.singletCost`](./SingletCost.lean#L25) | [`Preparation.singlet_nats`](./SingletCost.lean#L63) |
| Infimum of protocol rates with trace error | nats per copy | [`Preparation.operationalCost`](./PreparationRates.lean#L44) | [`Preparation.operational_eq`](./PreparationLimit.lean#L51) |
| Regularized entanglement of formation | nats per copy | [`EC`](./Powers.lean#L103) | [`EC_limit`](./Powers.lean#L105) |

[`Preparation.singlet_least`](./SingletCost.lean#L51) proves that the first infimum is attained as an asymptotically achievable rate. [`Preparation.operational_limit`](./PreparationLimit.lean#L54) gives the limit with the operational cost as its value.

## Protocols and resource units

[`Preparation.LOCC`](./LocalProtocols.lean#L13) is an inductive relation between a pure input vector and a density matrix. It describes finite rounds of local operations and classical communication. Alice or Bob applies a local isometry, reads a finite outcome register and announces the outcome. The continuation can depend on that outcome. A leaf outputs the state of its pure vector. The final density matrix is averaged over all recorded branches. Only branches of positive probability require a continuation.

[`Preparation.steers_kraus_iff`](./KrausSteps.lean#L32) identifies each such step with a refined Kraus instrument. For Alice the operators satisfy

$$
\sum_i K_i^\ast K_i=I,\qquad
(K_i\otimes I)x=\sqrt{p_i}\,y_i .
$$

The construction allows additional outcomes of probability zero, so that the isometry acts on the entire input space. [`Preparation.steers_of_kraus`](./KrausSteps.lean#L48) also accepts an instrument without extra outcomes. By uniqueness of purification up to a reference isometry, [`Preparation.steers_iff`](./LocalSteering.lean#L42) characterizes the possible branches by their average marginal on the untouched system. Bob's condition exchanges the roles of the parties.

[`Preparation.singlets_state`](./SingletCopies.lean#L45) identifies the grouped input with the tensor power of the two-qubit singlet. [`Preparation.singlet_iff`](./ResourceEquivalence.lean#L33) proves that its possible outputs are exactly those from a canonical maximally entangled vector of dimension $2^m$. A rate of $m/n$ ebits therefore costs $m\log(2)/n$ nats.

The two error criteria use the normalized trace distance $d_{\rm tr}$ and $D=2\sqrt{1-F}$, where $F$ is root fidelity. [`Preparation.trace_le_bures`](./BuresBounds.lean#L19) and [`Preparation.bures_sq`](./BuresBounds.lean#L36) give $d_{\rm tr}\le D$ and $D^2\le8d_{\rm tr}$, uniformly in the dimensions. [`Preparation.singlet_rate_iff`](./SingletCost.lean#L32) handles independent tolerances for rate and error.

## Converse

[`Preparation.LOCC.formation_le`](./ProtocolEntropy.lean#L15) inducts on the protocol. Convexity of formation and concavity of the entropy of the untouched marginal bound the output formation by the initial entanglement. On $m$ singlets this gives $E_F(\sigma)\le m\log 2$.

To pass to an approximate target, [`Preparation.tagged_cost`](./EnsembleTag.lean#L54) purifies an optimal ensemble while keeping vacant labels. [`Preparation.retained_conditional`](./LabelConditional.lean#L27) expresses its average entanglement as a conditional entropy given a copied label. [`Preparation.formation_continuity`](./FormationContinuity.lean#L20) uses nearby purifications and the Alicki–Fannes–Winter estimate. The relevant dimension is the dimension of one output subsystem. The number of ensemble labels does not enter the bound.

If $2d_{\rm tr}(\sigma,\rho^{\otimes n})\le t^2$, [`Preparation.converse_bound`](./RateConverse.lean#L21) gives

$$
E_C(\rho)\le\frac{m\log 2}{n}+p(\dim A,t).
$$

Here $p$ is [`Preparation.penalty`](./FormationContinuity.lean#L16). [`Preparation.penalty_power`](./PenaltyLimit.lean#L27) controls it per copy and [`Preparation.small_penalty`](./PenaltyLimit.lean#L37) makes it arbitrarily small. Hence [`Preparation.Achievable.lower`](./RateConverse.lean#L34) applies even when the block length is chosen separately for each requested accuracy.

## Achievability

1. **Exact dilution.** [`Preparation.spread`](./DilutionFrames.lean#L48) places the nonzero Schmidt weights at cyclically shifted positions of a $d$-dimensional register. Their average is maximally mixed. Alice realizes this ensemble and Bob changes the right frame. [`Preparation.prepare_mixed`](./ExactPreparation.lean#L26) gives a preparation whenever the Schmidt number is at most $d$.
2. **Choice of source.** [`Preparation.Source`](./SchmidtSource.lean#L17) stores a pure ensemble and its positive Schmidt probabilities. Draw a label $i$ with weight $w_i$, then a Schmidt index $j$ with conditional probability $\lambda_{ij}$. The random variable $X=-\log\lambda_{ij}$ has mean equal to the ensemble's average entanglement by [`Preparation.Source.mean_eq`](./SchmidtSource.lean#L48). Its mean and variance add on independent products by [`Preparation.Source.mean_join`](./SourceMoments.lean#L48) and [`Preparation.Source.variance_join`](./SourceMoments.lean#L67).
3. **All block lengths.** For $E_C(\rho)<a$, [`Preparation.efficient_block`](./SourceLengths.lean#L18) selects an optimal ensemble for a fixed block. Repeat it and cover the remaining copies with one of finitely many shorter ensembles. [`Preparation.source_bounds`](./SourceLengths.lean#L28) obtains $\mu_n\le na+b$ and $v_n\le nc+b$ for the mean and variance at every length.
4. **Truncation.** Retain only Schmidt probabilities at least $e^{-T}$. [`Preparation.keep_dimension`](./SpectrumTail.lean#L56) bounds the retained rank by $e^T$. [`Preparation.truncate`](./TruncatedVector.lean#L40) controls the squared trace error by the discarded probability, including when nothing survives. [`Preparation.mixture_sq`](./TraceMixtures.lean#L52) passes the estimate to a mixture. For $T>\mu_n$ and $d\ge e^T$, [`Preparation.Source.approximation`](./TypicalApproximation.lean#L17) gives a state $\sigma$ of Schmidt number at most $d$ with

$$
(T-\mu_n)^2 d_{\rm tr}(\sigma,\rho^{\otimes n})^2\le v_n .
$$

Taking $T=nr$ with $r>a$ makes the error vanish. [`Preparation.rounded_rates`](./DilutionRates.lean#L38) rounds up the number of entangled pairs. [`Preparation.direct_at_limit`](./PreparationLimit.lean#L33) and [`Preparation.least_tail_rate`](./PreparationLimit.lean#L46) show that the same optimal rate is available for every sufficiently large block length at a prescribed accuracy.

## Use in the paper

[`corollary_four_operational`](./OperationalResults.lean#L17) and [`corollary_four_correlated_operational`](./OperationalResults.lean#L26) combine the identification with the finite-copy argument of Corollary 4. The [comparison for arbitrary marginals](./MarginalCost.md) has its own proof and yields [`cost_product_operational`](./OperationalResults.lean#L32).
