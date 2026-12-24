# Cost of the product of the marginals

[Asymptotic statements](./README.md#asymptotic-statements) · [Paper index](./PaperIndex.md)

The paper cites the following comparison before Corollary 4. For every coupling $\omega$ of $\rho$ and $\sigma$,

$$
E_C(\rho\otimes\sigma)\le E_C(BD:EF)_\omega .
$$

[`cost_product`](./CostProduct.lean#L20) proves the comparison with no rank assumption, using the argument of [Schmitt, Theorem 1.1 and Lemma 1.2](https://arxiv.org/pdf/2612.24962#page=2). The stronger [`corollary_four_correlated`](./MainResults.lean#L109) takes the route in Section 4 of the paper, applying Theorem 1 to one copy at a time.

## Two identical marginals

[`MarginalCost.crossed`](./CostSwap.lean#L49) interchanges the second pairs of two copies. [`MarginalCost.crossed_left`](./CostSwap.lean#L53) and [`MarginalCost.crossed_right`](./CostSwap.lean#L59) identify the two marginals with $\rho\otimes\sigma$. The interchange is local across the indicated cut. [`MarginalCost.twice`](./CostRelabel.lean#L58) and [`MarginalCost.crossed_cost`](./CostSwap.lean#L65) show that the new cost is twice the old cost. It therefore suffices to treat a coupling of two copies of the same state.

Let $\omega$ have marginals $\rho,\rho$ and put $P=\rho\otimes\rho$. [`MarginalCost.convex`](./CostConvexity.lean#L58) proves convexity of regularized formation by retaining a variable number of copies of each state in [`MarginalCost.binary_prefix`](./CostConvexity.lean#L24). For small $t>0$ we will construct

$$
\sigma_t=P+t(P-\omega)
$$

and bound its cost above by $2E_C(\rho)+o(t)$. Since $P$ is a mixture of $\sigma_t$ and $\omega$ with weights $1/(1+t)$ and $t/(1+t)$, [`MarginalCost.recover`](./CostComparison.lean#L25) and [`MarginalCost.tangent`](./CostComparison.lean#L38) will then give [`MarginalCost.identical`](./CostComparison.lean#L48).

## The perturbation

[`MarginalCost.direction`](./CouplingDirection.lean#L21) constructs $K$ with $KP=\omega-P$ using a generalized inverse on the marginal support. [`MarginalCost.restrict_left`](./CouplingSupport.lean#L27) and [`MarginalCost.restrict_right`](./CouplingSupport.lean#L44) cover singular marginals. The matrix $K$ has range in the support of $P$ and the two partial traces of the first variation vanish when one input is fixed at $\rho$.

With $p=ct^2$, [`MarginalCost.perturb_apply`](./CouplingMap.lean#L59) gives the linear map

$$
T(X)=(1-p)X+p\operatorname{Tr}(X)P-\frac{t}{2}(KX+XK^*).
$$

Its Choi matrix represents the extension used in the perturbation argument, before weighting by the purifying amplitudes. [`MarginalCost.column_bound`](./CouplingChoi.lean#L29) bounds the rank-one Choi term for $K$ by $2c(I\otimes P)$. Completing the square with $I-tK$ gives [`MarginalCost.perturb_cp`](./CouplingMap.lean#L50). [`MarginalCost.Direction.product`](./CouplingMarginals.lean#L56) identifies $T(P)$ with $\sigma_t$. The output of an individual branch can have nonunit trace.

## Formation entropy on tensor powers

[`MarginalCost.Direction.output_left`](./CouplingMarginals.lean#L24) and [`MarginalCost.Direction.output_right`](./CouplingMarginals.lean#L40) prove that after averaging one input, the other marginal undergoes replacement by $\rho$ with probability $p$. On a subsystem of dimension $d$, [`MarginalCost.noise_increase`](./CostRadius.lean#L27) bounds the entropy increase, even with an arbitrary reference, by

$$
r_d(p)=p(2\log d+1-\log p).
$$

[`MarginalCost.Increase.product`](./CostEntropy.lean#L60) adds these bounds under tensor products. [`MarginalCost.Scheme.product`](./CostTensor.lean#L18) regroups the systems by party and verifies the averaged channel identities. [`MarginalCost.Scheme.power`](./CostTensor.lean#L58) iterates the construction.

[`MarginalCost.grid`](./CostRows.lean#L14) estimates the two entropies by averaging the rows and columns of the array of positive outputs in opposite orders. [`MarginalCost.Scheme.formation`](./CostSchemeBound.lean#L49) uses two independent copies of a minimizing ensemble. After division by the number of copies, [`MarginalCost.Scheme.rate`](./CostComparison.lean#L17) gives $E_C(\sigma_t)\le 2E_C(\rho)+2r_d(ct^2)$. Finally [`MarginalCost.radius_limit`](./CostRadius.lean#L51) proves that $2r_d(ct^2)/t$ tends to zero.
