# Strong additivity of minimum output von Neumann entropy

| Paper | Files |
| --- | --- |
| **Strong additivity of minimum output von Neumann entropy for all qubit-input channels** · Guocheng Zhen and Xin Wang | [Lean proofs and result guide](./StrongAdditivity/README.md) · [Axiom audit](./verification/Axioms.lean) |

**The target result.** For a channel $\Phi$ with a qubit input and an arbitrary finite-dimensional partner $\Psi$, the paper proves

$$
S_{\min}(\Phi\otimes\Psi)=S_{\min}(\Phi)+S_{\min}(\Psi).
$$

The argument passes through strong superadditivity of entanglement of formation under two different rank conditions. All entropies here are in nats.

**Formalization status.** [The qubit-input equality](./StrongAdditivity/RankConsequences.lean#L36), [Theorem 1 under (1A)](./StrongAdditivity/RankConsequences.lean#L17) and [both parts of Lemma S1](./StrongAdditivity/CycleClosure.lean#L28) have Lean proofs without additional mathematical hypotheses. The [proof guide](./StrongAdditivity/README.md) lists the corresponding results on entanglement cost and communication. The full upper-Schmidt-rank branch (1B) still depends on the two-row entropy compression inequality.

## Verification

Install [elan](https://github.com/leanprover/elan), then run from the repository root

```sh
lake exe cache get
lake build
lake env lean verification/Axioms.lean
```

The toolchain is Lean 4.34.0. The [manifest](./lake-manifest.json) pins [Lean-QIT](https://github.com/QuAIR/Lean-QIT/tree/8a931d4bda61ba503cfc0728704cfef5dedf2cff) and mathlib. The audit checks the transitive axioms of the project declarations. Explicit hypotheses are visible in the theorem types.
