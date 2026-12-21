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

## Implications and remaining estimates

| Target | Lean declaration | Hypothesis still required |
| --- | --- | --- |
| Theorem 1 for mixed states | [`strong_of_pure`](./Strong.lean#L74) | The pure-state inequality under the stated rank conditions |
| Corollary 3 | [`EF_add_of_strong`](./Strong.lean#L108) | Theorem 1 on the given product |

The distinguishing step of the manuscript is the lower bound for pure states. Its rank-two and bounded-Schmidt-rank cases are not yet closed. [Build and verification commands](../README.md#verification).
