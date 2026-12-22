# Strong additivity of minimum output von Neumann entropy

| Paper | Files |
| --- | --- |
| **Strong additivity of minimum output von Neumann entropy for all qubit-input channels** · Guocheng Zhen and Xin Wang | [Lean proofs and result guide](./StrongAdditivity/README.md) · [Axiom audit](./verification/Axioms.lean) |

**The target result.** For a channel $\Phi$ with a qubit input and an arbitrary finite-dimensional partner $\Psi$, the paper proves

$$
S_{\min}(\Phi\otimes\Psi)=S_{\min}(\Phi)+S_{\min}(\Psi).
$$

The argument passes through strong superadditivity of entanglement of formation under two different rank conditions. All entropies here are in nats.

## Results

| Statement | Lean proof |
| --- | --- |
| Theorem 1 · Strong superadditivity of entanglement of formation | [Either rank condition](./StrongAdditivity/TwoRow.lean#L35) |
| Corollary 2 · Minimum output entropy | [Additivity](./StrongAdditivity/MainResults.lean#L36) · [Witness restrictions](./StrongAdditivity/WitnessResults.lean#L15) |
| Corollary 3 · Entanglement of formation | [Product equality](./StrongAdditivity/MainResults.lean#L42) |
| Corollary 4 · Entanglement cost | [Products](./StrongAdditivity/MainResults.lean#L47) · [Correlated states](./StrongAdditivity/MainResults.lean#L52) |
| Corollary 5 · Classical communication | [Fixed average](./StrongAdditivity/MainResults.lean#L66) · [Holevo information and capacity](./StrongAdditivity/MainResults.lean#L86) |

The [proof guide](./StrongAdditivity/README.md) links the definitions, the two- and six-block inequalities, the support classification and the [asymptotic statements](./StrongAdditivity/README.md#asymptotic-statements). Entanglement cost is expressed as regularized entanglement of formation.

## Verification

Install [elan](https://github.com/leanprover/elan), then run from the repository root

```sh
lake exe cache get
lake build
lake env lean verification/Axioms.lean
```

The toolchain is Lean 4.34.0. The [manifest](./lake-manifest.json) pins [Lean-QIT](https://github.com/QuAIR/Lean-QIT/tree/8a931d4bda61ba503cfc0728704cfef5dedf2cff) and mathlib. The audit checks the transitive axioms of the project declarations. Explicit hypotheses are visible in the theorem types.
