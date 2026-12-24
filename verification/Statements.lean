import StrongAdditivity

/-!
# Statements of the paper

Each example checks the type of a proved result against a separate statement.
Rank tests use the dimension of the actual support, the maximum over nonzero
vectors, and the maximum output rank on pure inputs. All logarithms are natural.
-/

open QIT Matrix StrongAdditivity Filter
open scoped Topology MatrixOrder ComplexOrder

namespace Verification

section Main

variable {A B C D E F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

-- The strict gap is witnessed by an entangled pure input.
example [Nonempty A] [Nonempty C] (Φ : Channel A B) (Ψ : Channel C D) :
    Smin (Φ.prod Ψ) ≠ Smin Φ + Smin Ψ ↔
    ∃ z : PureVector (A × C), ¬ QIT.IsSeparable.{0,0,0} z.state ∧
      entropy ((Φ.prod Ψ).applyState z.state) < Smin Φ + Smin Ψ :=
  failure_iff_entangled Φ Ψ

-- Theorem 1. No product assumption on the four-party state.
example (ω : State ((B × E) × (D × F)))
    (h : Module.finrank ℂ (supp ω.marginalA) ≤ 2 ∨ upperRank (supp ω.marginalA) ≤ 2) :
    EF ω.marginalA + EF ω.marginalB ≤ EF (groupPairs ω) :=
  strong_eligible ω ((eligible_iff_ranks _).mpr h)

-- Every positive diagonal scaling gives a state outside both earlier classes.
example (d : Tri → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ ρ : State (Tri × Tri),
      (∀ v, v ∈ supp ρ ↔ ∃ H : CMatrix Tri, Hᵀ = -H ∧ coeff v = realDiag d * H) ∧
      ρ.matrix.rank = 3 ∧ upperRank (supp ρ) = 2 ∧
      (∀ v ∈ supp ρ, v ≠ 0 → schmidtRank v = 2) ∧
      supp ρ.marginalA = ⊤ ∧ supp ρ.marginalB = ⊤ ∧
      ¬ UnitaryCross (supp ρ) ∧ StrongAt ρ := by
  obtain ⟨ρ,hρ⟩ := Qutrit.scaledSpace_state hd
  refine ⟨ρ,?_,Qutrit.strict_extension hd ρ hρ⟩
  rw [hρ]
  exact Qutrit.mem_scaledSpace d

-- Corollary 2. The partner has arbitrary nonzero finite input dimension.
example [Nonempty A] [Nonempty C] (Φ : Channel A B) (Ψ : Channel C D)
    (h : Fintype.card A ≤ 2 ∨ maxOutputRank Φ ≤ 2) :
    Smin (Φ.prod Ψ) = Smin Φ + Smin Ψ :=
  corollary_two Φ Ψ (h.imp_right (maxOutputRank_le Φ 2).mp)

example [Nonempty C] (Φ : Channel (Fin 2) B) (Ψ : Channel C D) :
    Smin (Φ.prod Ψ) = Smin Φ + Smin Ψ :=
  qubit_minimum Φ Ψ (Fintype.card_fin 2).le

example (V : ReferenceIsometry A (B × E)) (W : ReferenceIsometry C (D × F))
    (z : PureVector (A × C))
    (h : entropy ((V.outputChannel.prod W.outputChannel).applyState z.state) <
      Smin V.outputChannel + Smin W.outputChannel) :
    Module.finrank ℂ (supp z.state.marginalA) = Module.finrank ℂ (supp z.state.marginalB) ∧
    3 ≤ Module.finrank ℂ (supp z.state.marginalA) ∧
    3 ≤ upperRank (imageSpace V (supp z.state.marginalA)) ∧
    3 ≤ upperRank (imageSpace W (supp z.state.marginalB)) :=
  necessary_ranks V W z h

example [Nonempty A] [Nonempty C] (V : ReferenceIsometry A (B × E))
    (W : ReferenceIsometry C (D × F))
    (h : Smin (V.outputChannel.prod W.outputChannel) ≠ Smin V.outputChannel + Smin W.outputChannel) :
    (3 ≤ Fintype.card A ∧ 3 ≤ Fintype.card B ∧ 3 ≤ Fintype.card E) ∧
    (3 ≤ Fintype.card C ∧ 3 ≤ Fintype.card D ∧ 3 ≤ Fintype.card F) := by
  obtain ⟨⟨ha,hb,he,_⟩,hc,hd,hf,_⟩ := counterexample_dimensions V W h
  exact ⟨⟨ha,hb,he⟩,hc,hd,hf⟩

-- Corollaries 3 and 4. Cost is the regularized entanglement of formation.
example (ρ : State (B × E)) (σ : State (D × F))
    (h : Module.finrank ℂ (supp ρ) ≤ 2 ∨ upperRank (supp ρ) ≤ 2) :
    EF (pairProd ρ σ) = EF ρ + EF σ :=
  corollary_three ρ ((eligible_iff_ranks _).mpr h) σ

example (ρ : State (B × E)) :
    Tendsto (fun n : ℕ => EF (ρ.tensorPowerBipartite n) / n) atTop (𝓝 (EC ρ)) :=
  EC_limit ρ

example (ρ : State (B × E)) (σ : State (D × F))
    (h : Module.finrank ℂ (supp ρ) ≤ 2 ∨ upperRank (supp ρ) ≤ 2) :
    EC ρ = EF ρ ∧ EC (pairProd ρ σ) = EF ρ + EC σ :=
  corollary_four ρ ((eligible_iff_ranks _).mpr h) σ

example (ω : State ((B × E) × (D × F)))
    (h : Module.finrank ℂ (supp ω.marginalA) ≤ 2 ∨ upperRank (supp ω.marginalA) ≤ 2) :
    EF ω.marginalA + EC ω.marginalB ≤ EC (groupPairs ω) :=
  corollary_four_correlated ω ((eligible_iff_ranks _).mpr h)

-- Equation (costproduct) holds for every four-party state.
example (ω : State ((B × E) × (D × F))) :
    EC (groupPairs ω) ≥ EC (pairProd ω.marginalA ω.marginalB) :=
  cost_product ω

-- Operational cost. The finite protocols for the singlet formula use
-- an actual tensor power of the singlet vector, up to register grouping.
open Preparation in
example (m : ℕ) :
    (singlets m).state = TwoQubit.singletPureVector.state.tensorPowerBipartite m :=
  singlets_state m

open Preparation in
example (ρ : State (A × B)) :
    IsLeast {e : ℝ | ∀ ε > 0, ∀ δ > 0, ∃ n : ℕ, 0 < n ∧ ∃ m : ℕ,
      |e - (m : ℝ) / n| ≤ δ ∧
      ∃ σ : State (TensorPower A n × TensorPower B n), LOCC (singlets m) σ ∧
        2 * Real.sqrt (1 - σ.fidelity (ρ.tensorPowerBipartite n)) ≤ ε}
      (EC ρ / Real.log 2) := singlet_least ρ

open Preparation in
example (ρ : State (A × B)) :
    Tendsto (fun n : ℕ => EF (ρ.tensorPowerBipartite n) / n) atTop
      (𝓝 (singletCost ρ * Real.log 2)) := by
  rw [singlet_nats]
  exact operational_limit ρ

open Preparation in
example (ρ : State (A × B)) (σ : State (C × D))
    (h : Module.finrank ℂ (supp ρ) ≤ 2 ∨ upperRank (supp ρ) ≤ 2) :
    operationalCost ρ = EF ρ ∧
      operationalCost (pairProd ρ σ) = EF ρ + operationalCost σ :=
  corollary_four_operational ρ ((eligible_iff_ranks _).mpr h) σ

open Preparation in
example (ω : State ((A × B) × (C × D)))
    (h : Module.finrank ℂ (supp ω.marginalA) ≤ 2 ∨ upperRank (supp ω.marginalA) ≤ 2) :
    EF ω.marginalA + operationalCost ω.marginalB ≤ operationalCost (groupPairs ω) :=
  corollary_four_correlated_operational ω ((eligible_iff_ranks _).mpr h)

open Preparation in
example (ω : State ((A × B) × (C × D))) :
    operationalCost (pairProd ω.marginalA ω.marginalB) ≤ operationalCost (groupPairs ω) :=
  cost_product_operational ω

-- Corollary 5. The fixed-average condition only tests the occupied input support.
example (V : ReferenceIsometry A (B × E)) (Ψ : Channel C D) (τ : State (A × C))
    (h : Module.finrank ℂ (supp τ.marginalA) ≤ 2 ∨
      upperRank (imageSpace V (supp τ.marginalA)) ≤ 2) :
    fixedChi (V.outputChannel.prod Ψ) τ ≤
      fixedChi V.outputChannel τ.marginalA + fixedChi Ψ τ.marginalB := by
  rw [← rank_eq_dim,upperRank_le] at h
  exact corollary_five_local V Ψ τ h

example (Φ : Channel A B) (Ψ : Channel C D)
    (h : Fintype.card A ≤ 2 ∨ maxOutputRank Φ ≤ 2) (τ : State (A × C)) :
    fixedChi (Φ.prod Ψ) τ ≤ fixedChi Φ τ.marginalA + fixedChi Ψ τ.marginalB :=
  corollary_five_fixed Φ Ψ (h.imp_right (maxOutputRank_le Φ 2).mp) τ

example [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (Φ : Channel A B) (Ψ : Channel C D)
    (h : Fintype.card A ≤ 2 ∨ maxOutputRank Φ ≤ 2) :
    chi (Φ.prod Ψ) = chi Φ + chi Ψ ∧ capacity Φ = chi Φ ∧
      capacity (Φ.prod Ψ) = chi Φ + capacity Ψ :=
  corollary_five Φ Ψ (h.imp_right (maxOutputRank_le Φ 2).mp)

-- The n-copy identity before the coding theorem and the limit in nats.
example [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (Φ : Channel A B) (Ψ : Channel C D)
    (h : Fintype.card A ≤ 2 ∨ maxOutputRank Φ ≤ 2) (n : ℕ) :
    blockChi (Φ.prod Ψ) n = n * chi Φ + blockChi Ψ n :=
  eligible_block_chi Φ Ψ (h.imp_right (maxOutputRank_le Φ 2).mp) n

example [Nonempty A] [Nonempty B] (Φ : Channel A B) :
    Tendsto (fun n : ℕ => blockChi Φ n / n) atTop (𝓝 (capacity Φ)) :=
  capacity_limit Φ

example [Nonempty C] (Ψ : Channel C D) :
    Smin (Qutrit.first.outputChannel.prod Ψ) = Smin Qutrit.first.outputChannel + Smin Ψ ∧
    Smin (Qutrit.second.outputChannel.prod Ψ) = Smin Qutrit.second.outputChannel + Smin Ψ :=
  Qutrit.minimum_equalities Ψ

end Main

section Supplement

variable {B E D F : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

-- Lemma S1. Choose a single scalar maximum before choosing the block dimensions.
example (K : Fin 2 → Matrix B E ℂ)
    (hk : ∀ i j, hsInner (K i) (K j) = (1 : CMatrix (Fin 2)) i j)
    (C : CMatrix (Fin 2)) (hc : C.IsHermitian) :
    ∃ x : PureVector (Fin 2),
      (∀ z : PureVector (Fin 2), Jscalar K C z.amp ≤ Jscalar K C x.amp) ∧
      ∀ {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
        (Y : Fin 2 → Matrix D F ℂ), tupleMass Y = 1 →
          J₀ K C Y ≤ Jscalar K C x.amp :=
  two_block_matrix K hk C hc

example (d : Slot → ℝ) :
    let K : Slot → CMatrix Tri := fun s => Matrix.single (position s).1 (position s).2 1
    ∃ x : PureVector Slot,
      (∀ z : PureVector Slot, Jscalar K (diagC d) z.amp ≤ Jscalar K (diagC d) x.amp) ∧
      ∀ {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
        (Y : Slot → Matrix D F ℂ), tupleMass Y = 1 →
          J₀ K (diagC d) Y ≤ Jscalar K (diagC d) x.amp := by
  have he : columns sixIso = fun s => Matrix.single (position s).1 (position s).2 1 :=
    funext six_matrix_unit
  simpa only [he] using six_block_matrix d

-- Retaining the measured average and the classical relative entropy.
example (V : ReferenceIsometry (Fin 2) (B × E)) (y : PureVector (Fin 2 × (D × F)))
    (hr : (V.applyPureVector y).state.marginalA.matrix.rank = 2) :
    klRoof V.outputChannel (outcome y) y.state.marginalA + retained y ≤ jointEnt V y :=
  retained_kl_rank_two V y hr

example (V : ReferenceIsometry (Fin 2) (B × E)) (y : PureVector (Fin 2 × (D × F)))
    (hr : (V.applyPureVector y).state.marginalA.matrix.rank = 2) :
    EF (V.applyPureVector y).state.marginalA + retained y ≤ jointEnt V y :=
  retained_two V y hr

example (Φ : Channel (Fin 2) B) (τ : State (Fin 2 × D)) :
    Smin Φ + blockMean τ ≤ entropy ((Φ.prod (Channel.idChannel D)).applyState τ) :=
  qubit_reference_minimum Φ τ

-- The KL term is sharp for copying in the computational basis.
example :
    let V := copyIso (Fin 2)
    let y := coherent V
    let ω := (V.applyPureVector y).state
    QIT.IsSeparable.{0,0,0} ω.marginalA ∧ QIT.IsSeparable.{0,0,0} ω.marginalB ∧
    EF ω.marginalA + retained y = 0 ∧ EF ω.marginalB = 0 ∧
    klRoof V.outputChannel (outcome y) y.state.marginalA = Real.log 2 ∧
    jointEnt V y = Real.log 2 :=
  ⟨copied_marginals.1,copied_marginals.2.1,log_two_gain⟩

-- The positive excess in rank three coexists with additivity of the channel minimum.
open RankThree in
example :
    QIT.IsSeparable.{0,0,0} ζ.state.marginalB ∧
    Real.binEntropy (1/4) + retained (coherent (rotate W)) -
        entropy (groupPairs ζ.state).marginalA = 1/4 * Real.log (4096/2187) ∧
    Smin (V.outputChannel.prod W.outputChannel) = Smin V.outputChannel + Smin W.outputChannel ∧
    Smin (V.outputChannel.prod W.outputChannel) = Real.binEntropy (1/4) :=
  ⟨separable_DF,minimum_excess,product_minimum⟩

-- The frame is fixed before the expansion.
example (z : PureVector ((B × E) × (D × F)))
    (hr : z.state.marginalA.matrix.rank = 2) (K : Fin 2 → Matrix B E ℂ)
    (hk : ∀ i j, hsInner (K i) (K j) = (1 : CMatrix (Fin 2)) i j)
    (hv : supp z.state.marginalA = (isometryOfFrame K hk).matrix.mulVecLin.range) :
    ∃ Y : Fin 2 → Matrix D F ℂ,
      combine K Y = coeff (z.reindex (Equiv.prodProdProdComm B E D F)).amp ∧
      tupleMass Y = 1 ∧ (∀ i, 0 < hsSq (Y i)) ∧
      EF z.state.marginalB ≤ ∑ i, hsSq (Y i) * matrixEntropy (Y i) ∧
      EF z.state.marginalA + ∑ i, hsSq (Y i) * matrixEntropy (Y i) ≤
        matrixEntropy (combine K Y) :=
  retained_matrices z hr K hk hv

-- Lemma S2. Full local supports matter in this classification.
example (ρ : State (B × E)) (hb : 3 ≤ Fintype.card B) (he : 3 ≤ Fintype.card E)
    (hl : supp ρ.marginalA = ⊤) (hr : supp ρ.marginalB = ⊤)
    (hu : upperRank (supp ρ) ≤ 2) :
    UnitaryCross (supp ρ) ∨ FullScaledSkew (supp ρ) :=
  support_classification ρ hb he hl hr ((upperRank_le _ _).mp hu)

-- The reduced case has exact upper rank two before the change of bases.
example (K : Submodule ℂ (B × E → ℂ)) (hb : 3 ≤ Fintype.card B) (he : 3 ≤ Fintype.card E)
    (hr : FullRange (supportMatrix K))
    (hk : ∀ v : E → ℂ, (∀ z, supportMatrix K z *ᵥ v = 0) → v = 0)
    (hu : upperRank K ≤ 2) :
    upperRank K = 2 ∧ (RankSpace.Cross (supportMatrix K) ∨ EquivalentAlternating K) := by
  have hm := (upperRank_le K 2).mp hu
  have h := (reduced_iff_kernel K).mpr ⟨hr,hk⟩
  exact ⟨h.upper_two (by omega) (by omega) hm,reduced_rank_cases K hb he hr hk hm⟩

-- Lemma S3. Off-diagonal blocks may vanish.
example (Z : Matrix (Tri × D) (Tri × F) ℂ)
    (hz : ∀ i, blockAt Z i i = 0) (hu : HS Z = 1)
    (L : Matrix Tri Tri ℝ) (hm : ∀ i j, |L i j| = HS (blockAt Z i j))
    (hs : ∀ i k j, i ≠ k → i ≠ j → k ≠ j → L i j * L k j ≤ 0) :
    matrixEntropy (complexify L) +
      ∑ s, HS (offBlocks Z s) ^ 2 * matrixEntropy (offBlocks Z s) ≤ matrixEntropy Z :=
  six_blocks Z hz hu L hm hs

end Supplement

section UniformEstimates

open StrongAdditivity.IntegralProbe StrongAdditivity.Regulation
open StrongAdditivity.Regulation.Samples

variable {I B E : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I}
    {w : u.Samples K C} {o : IntegralProbe.Ordering u} {c a : ℝ} {Y : w.Tuples}
    {α : ℕ → Type} {N W : w.ActionField α}

-- Lemma S4. All directions of a uniformly controlled family share the same tail.
example (h : CycleData u K C a) (ha : a ≤ 1/2) (hr : Repair w o c Y)
    (hl : w.UniformActions N W) (q : ℕ) :
    ∀ᶠ j in atTop, ∀ i (p : α j),
      (i ∈ o.rows → |iterated (rowSquare (w j).Y (N j p) i (u.row.mate i))| ≤ w.scale.x j ^ q) ∧
      (i ∈ o.cols → |iterated (colSquare (w j).Y (N j p) i (u.col.mate i))| ≤ w.scale.x j ^ q) :=
  hr.uniform_probe h ha hl q

-- Lemma S5. Either orientation, uniformly on every fixed bounded frequency interval.
example (h : CycleData u K C a) (ha : a ≤ 1/2) (hr : Repair w o c Y)
    (hl : w.UniformActions N W) (b : ℝ) (hb : 0 ≤ b) (q : ℕ) :
    ∀ᶠ j in atTop, ∀ m i (p : α j) t, |t| ≤ b →
      w.transportAt m i j (N j p) t ≤ w.scale.x j ^ q :=
  hr.uniform_transport h ha hl hb q

-- The comparison cutoff on the repaired sequence is eventually the
-- exponential floor plus the displacement and the maximum action error.
example (hr : Repair w o c Y) (v : w.Probe) :
    ∃ d : Level w.scale, CutData v Y o c d ∧
      ∀ᶠ j in atTop, (d.rate j)^128 =
        Real.exp (-√((w.scale.x j)⁻¹)) + √(tupleMass ((w j).Y - Y j)) +
          maxError (v.D j - v.T j) :=
  hr.paper_level v

-- This form is uniform even when the dimension varies with the real scale.
example (h : CycleData u K C a) (ha : a ≤ 1/2) (hb : Majorant o K C c)
    (b : ℝ) (ht : 0 ≤ b) (d q : ℕ) :
    ∃ k : ℕ, ∀ᶠ M : ℝ in atTop, ∀ s : Stage I,
      s.Bounds o K C c d M⁻¹ ((M^k)⁻¹) → s.Conclusions o b ((M^q)⁻¹) :=
  uniform_estimates h ha hb ht d q

end UniformEstimates

section ExpandedStatements

open StrongAdditivity.IntegralProbe StrongAdditivity.RelativeLog
open scoped Matrix.Norms.L2Operator

variable {A B D E F I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    [Fintype I] [DecidableEq I]

example (ω : State ((B × E) × (D × F))) (h : Paper.ranks ω.marginalA) :
    sInf (Paper.formationValues ω.marginalA) + sInf (Paper.formationValues ω.marginalB) ≤
    sInf (Paper.formationValues (ω.reindex (Equiv.prodProdProdComm B E D F))) :=
  Paper.theorem_one ω h

example {X Y : CMatrix A} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    0 ≤ g (X+Y) - g X - g Y ∧
      g (X+Y) - g X - g Y ≤ phi (X.trace.re + Y.trace.re) - phi X.trace.re - phi Y.trace.re :=
  Paper.exact_mix hx hy

example (ρ σ : State (B × D)) :
    let δ := ρ.normalizedTraceDistance σ
    |conditional ρ - conditional σ| ≤ 2*δ*Real.log (Fintype.card B) +
      2*(1+δ)*(binaryEntropy (δ/(1+δ))*Real.log 2) :=
  Paper.conditional_continuity ρ σ

example (u : Regulation I) (U : I → BasisU A) (H : I → CMatrix A)
    (hh : ∀ i, 0 ≤ H i) {R : ℝ} (hR : 2 < R) :
    let f := repairStep u.row.mate u.col.mate U H R⁻¹
    ∃ Z, f Z = Z ∧ Tendsto (fun n : ℕ => totalNorm (f^[n] 0 - Z)) atTop (𝓝 0) := by
  obtain ⟨_,Z,_,he,_,hl⟩ := Paper.repair_trace_rate u U H hh hR
  exact ⟨Z,he,hl⟩

example {i k : I} (h : i ≠ k) (z : Parameter) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    Lower (rowMap h z).K a ∧ Lower (colMap h z).K a :=
  Paper.probe_lower h z ha ha'

-- Both cycles used by the proof, without assuming gaps on any of the five components.
example (V : ReferenceIsometry (Fin 2) (B × E)) {C : CMatrix (Fin 2)}
    (hc : C.IsHermitian) {a t : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (ht : 0 < t) :
    AllEstimates (pair_data V hc ha ha' ht) :=
  component_estimates (pair_data V hc ha ha' ht)

example (d : Slot → ℝ) {a t : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (ht : 0 < t) :
    AllEstimates (six_data d ha ha' ht) :=
  component_estimates (six_data d ha ha' ht)

-- Explicit exponents, scale and normalization on both sides.
example (u : Regulation I) (S : GainMap I) (Y : I → CMatrix A) {s a b M l c : ℝ}
    (h : Estimates u S s a b M l c Y) :
    let V := s • combine S.K Y
    let q := base I a b * (M^2)⁻¹ * l^3 * Real.exp (-|c|)
    let d := 1 + Real.log M + |Real.log l| + |c|
    (∃ R : S.B → CMatrix A, Respects S.K (reference u.row Y) R ∧
      q • restricted S.K R ≤ V * Vᴴ ∧ V * Vᴴ ≤ upper I • restricted S.K R) ∧
    (∃ T : S.E → CMatrix A, Respects (adjBlocks S.K) (reference u.col (adjBlocks Y)) T ∧
      q • restricted (adjBlocks S.K) T ≤ Vᴴ * V ∧ Vᴴ * V ≤ upper I • restricted (adjBlocks S.K) T) ∧
    ∀ Z : I → CMatrix A,
      HS (logLeft V * (s • combine S.K Z) -
        s • combine S.K (fun i => logLeft (Y i) * Z i)) ≤
          2 * logConstant I a b * d * √(tupleMass Z) ∧
      HS ((s • combine S.K Z) * logRight V -
        s • combine S.K (fun i => Z i * logRight (Y i))) ≤
          2 * logConstant I a b * d * √(tupleMass Z) := by
  obtain ⟨⟨R,hR,_,hr⟩,⟨T,hT,_,ht⟩,hz⟩ := h
  exact ⟨⟨R,hR,hr⟩,⟨T,hT,ht⟩,hz⟩

end ExpandedStatements

end Verification
