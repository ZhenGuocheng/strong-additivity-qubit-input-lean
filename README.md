# Strong additivity of minimum output von Neumann entropy for all qubit-input channels

**Guocheng Zhen** and **Xin Wang**

[arXiv:2612.35180](https://arxiv.org/abs/2612.35180) · [Paper repository](https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper) · [PDF with supplement](https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/main/paper/Strong-Additivity.pdf) · [Citation](https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper#citation)

This is the Lean 4 companion to the [paper and supplement](https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper#reading-guide). Start with the [formal statements](./StrongAdditivity/PaperStatements.lean) of Theorem 1 and Corollaries 2–5, or follow Sections S1–S6 in the [proof guide](./StrongAdditivity/README.md). The [paper index](./StrongAdditivity/PaperIndex.md) connects individual formulas in a [fixed revision of the LaTeX source](https://github.com/ZhenGuocheng/strong-additivity-qubit-input-paper/blob/1896737e3988c3fc31ac5ea7eaac58ae81072f94/paper/Strong-Additivity.tex) to the corresponding Lean declarations.

[Results](#results) · [Proof structure](#proof-structure) · [Verification](#verification)

## Main result

For every channel $\Phi$ with a qubit input and every finite-dimensional partner $\Psi$, [`qubit_minimum`](./StrongAdditivity/RankConsequences.lean#L28) proves

$$
S_{\min}(\Phi\otimes\Psi)=S_{\min}(\Phi)+S_{\min}(\Psi).
$$

The same conclusion holds when every pure input to $\Phi$ gives an output of rank at most two. Any counterexample would require input, output and Stinespring environment dimensions of at least three on **each** side.

## Results

| Paper | Lean proofs |
| --- | --- |
| Theorem 1 · Strong superadditivity of entanglement of formation for correlated pairs | [`strong_eligible`](./StrongAdditivity/TwoRow.lean#L42) · [`strong_rank_two`](./StrongAdditivity/RankBranches.lean#L17) · [`strong_upper_two`](./StrongAdditivity/TwoRow.lean#L31) |
| Corollary 2 · Minimum output entropy and necessary conditions for a counterexample | [`corollary_two`](./StrongAdditivity/MainResults.lean#L93) · [`necessary_ranks`](./StrongAdditivity/SchmidtBounds.lean#L34) · [`counterexample_dimensions`](./StrongAdditivity/WitnessResults.lean#L42) |
| Corollary 3 · Entanglement of formation on products | [`corollary_three`](./StrongAdditivity/MainResults.lean#L99) |
| Corollary 4 · Entanglement cost on products and correlated extensions | [`corollary_four`](./StrongAdditivity/MainResults.lean#L104) · [`corollary_four_correlated`](./StrongAdditivity/MainResults.lean#L109) · [Operational form](./StrongAdditivity/OperationalCost.md) |
| Corollary 5 · Fixed-average Holevo information, single-use capacity and classical capacity | [`corollary_five_local`](./StrongAdditivity/MainResults.lean#L126) · [`corollary_five_fixed`](./StrongAdditivity/MainResults.lean#L133) · [`corollary_five`](./StrongAdditivity/MainResults.lean#L146) |
| Section 6 · Examples separating the two rank conditions | [`Qutrit.example_ranks`](./StrongAdditivity/NumericalPairs.lean#L24) · [`Qutrit.channel_maxima`](./StrongAdditivity/NumericalPairs.lean#L29) · [`Qutrit.entangled_outputs`](./StrongAdditivity/QutritExamples.lean#L35) |

Entropies and rates are in nats unless stated otherwise. [`Preparation.operational_eq`](./StrongAdditivity/PreparationLimit.lean#L51) identifies LOCC preparation cost with [`EC`](./StrongAdditivity/Powers.lean#L103), the regularized entanglement of formation. [`Preparation.singlet_nats`](./StrongAdditivity/SingletCost.lean#L63) gives the conversion from ebits. The [comparison for arbitrary marginals](./StrongAdditivity/MarginalCost.md) is proved separately from Corollary 4. [`capacity_limit`](./StrongAdditivity/Capacity.lean#L26) uses Lean-QIT's coding theorem for operational classical capacity.

The [statement module](./StrongAdditivity/PaperStatements.lean) gives the spectral and ensemble formulations of Theorem 1 and Corollaries 2–5. [`Paper.ensemble_bijection`](./StrongAdditivity/PositiveEnsembles.lean#L41) specifies transport on positive-weight labels. [`Paper.six_blocks_dependent`](./StrongAdditivity/BlockPadding.lean#L71) permits different row and column block sizes.

## Proof structure

Theorem 1 concerns the support of one marginal. Section S1 treats supports of dimension at most two. Section S2 assumes that every vector in the support has Schmidt rank at most two and classifies the possible supports. Both cases use Lemma S1. Its two-block and six-block inequalities follow from a common continuous argument in Sections S3–S6.

| Supplement | Lean proofs |
| --- | --- |
| S1 · Two-block and six-block scalar reduction, supporting cost and retained average | [`two_block_matrix`](./StrongAdditivity/CycleClosure.lean#L24) · [`six_block_matrix`](./StrongAdditivity/SixMatrix.lean#L11) · [`retained_two_kl`](./StrongAdditivity/MainResults.lean#L70) · [`retained_matrices`](./StrongAdditivity/FrameRetention.lean#L53) |
| S2 · Support classification and the signed six-block inequality | [`support_classification`](./StrongAdditivity/ExactClassification.lean#L71) · [`six_blocks`](./StrongAdditivity/SixSigns.lean#L36) |
| S3 · Maximizers and simultaneous repair | [`IntegralProbe.samples_from_maxima`](./StrongAdditivity/RepairedSequence.lean#L50) · [`Paper.repair_trace_rate`](./StrongAdditivity/TraceRepairRate.lean#L13) |
| S4 · Variations on two copies and the integrated commutator estimate | [`IntegralProbe.Repair.paper_level`](./StrongAdditivity/RepairOptimal.lean#L24) · [`IntegralProbe.Repair.uniform_probe`](./StrongAdditivity/RepairOptimal.lean#L73) · [`IntegralProbe.component_estimates`](./StrongAdditivity/ComponentEstimates.lean#L111) |
| S5 · Fourier transport in both orientations | [`IntegralProbe.Repair.uniform_transport`](./StrongAdditivity/RepairOptimal.lean#L79) · [`IntegralProbe.uniform_estimates`](./StrongAdditivity/StageBounds.lean#L34) · [`Paper.real_scales`](./StrongAdditivity/UniformScales.lean#L20) |
| S6 · One cycle, a common diagonal basis and removal of the regularizations | [`Regulation.Samples.diagonal_gauge`](./StrongAdditivity/DiagonalGauge.lean#L20) · [`IntegralProbe.best_eq_fixed`](./StrongAdditivity/ContinuousScalar.lean#L32) · [`IntegralProbe.rectangular`](./StrongAdditivity/RemoveRegulation.lean#L43) |

## Verification

Install [elan](https://github.com/leanprover/elan), then clone this repository.

```sh
git clone https://github.com/ZhenGuocheng/strong-additivity-qubit-input-lean.git
cd strong-additivity-qubit-input-lean
```

From the repository root, build the proofs and run the four checks.

```sh
lake exe cache get
lake build
lake env lean -DautoImplicit=false verification/Statements.lean
lake env lean -DautoImplicit=false verification/ProofRoute.lean
lake env lean -DautoImplicit=false verification/Axioms.lean
lake env lean -DautoImplicit=false --run verification/Replay.lean
```

The [toolchain](./lean-toolchain) selects Lean 4.34.0. The [manifest](./lake-manifest.json) pins [Lean-QIT](https://github.com/QuAIR/Lean-QIT/tree/8a931d4bda61ba503cfc0728704cfef5dedf2cff) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/5ed2965256430c3649e86755f9576b54eca72435).

- [Statements](./verification/Statements.lean) checks the results against separately written theorem types.
- [ProofRoute](./verification/ProofRoute.lean) follows references in elaborated proofs and definitions. The [index](./StrongAdditivity/PaperIndex.md) links these steps to the TeX source.
- [Axioms](./verification/Axioms.lean) checks the transitive axioms of every declaration in the project. It allows only `propext`, `Classical.choice` and `Quot.sound`.
- [Replay](./verification/Replay.lean) starts with the external dependencies and rechecks the project declarations in import order using Lean’s kernel.
