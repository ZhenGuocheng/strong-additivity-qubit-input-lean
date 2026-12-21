import StrongAdditivity.Inputs
import StrongAdditivity.Costs
import StrongAdditivity.Expansion
import StrongAdditivity.Strong

/-!
# From the two-block scalar estimate to the strengthened convex roof

For an isometry `V` with orthonormal columns `Kᵢ`, the normalized tuple of
rectangular blocks is a pure vector `y`. Its rows are the blocks `Yᵢ`. We work
with the identity `G(Yᵢ) = pᵢ log pᵢ - pᵢ S[Yᵢ]`. All costs are Hermitian.

The step from scalar domination to the bound with the KL term is valid in
any finite dimension in which the scalar estimate holds.
-/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped ComplexOrder MatrixOrder

variable {I B E D F : Type} [Fintype I] [DecidableEq I]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

/-- Entanglement of the full matrix `∑ᵢ Kᵢ ⊗ Yᵢ`. -/
def jointEnt (V : ReferenceIsometry I (B × E)) (y : PureVector (I × (D × F))) :=
  entropy (groupPairs (V.applyPureVector y).state).marginalA

def blockObjective (V : ReferenceIsometry I (B × E)) (C : CMatrix I)
    (y : PureVector (I × (D × F))) : ℝ :=
  -jointEnt V y + shannon (outcome y) + retained y - charge C y.state.marginalA.matrix

def scalarObjective (V : ReferenceIsometry I (B × E)) (C : CMatrix I)
    (x : PureVector I) : ℝ :=
  -signal V.outputChannel x + shannon (diagProb x.state) - charge C x.state.matrix

/-- Scalar comparison (S2) at a fixed tuple. The quantifier over costs
includes the complex off-diagonal entry. -/
def ScalarDominance (V : ReferenceIsometry I (B × E)) (y : PureVector (I × (D × F))) : Prop :=
  ∀ C : CMatrix I, C.IsHermitian →
    ∃ x : PureVector I, blockObjective V C y ≤ scalarObjective V C x

/-- The pointwise form of Lemma S1(i), the analytic input in the rank-two proof. -/
def TwoBlockEstimate : Prop :=
  ∀ {B E D F : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    (V : ReferenceIsometry (Fin 2) (B × E)) (y : PureVector (Fin 2 × (D × F))),
    ScalarDominance V y

theorem diag_eq_outcome (y : PureVector (I × D)) :
    diagProb y.state.marginalA = outcome y := by
  apply Subtype.ext
  funext i
  exact (outcome_eq_diag y i).symm

def penalized (Φ : Channel I B) (p : Law I) (x : PureVector I) :=
  signal Φ x + divergence (diagProb x.state) p

def klRoof (Φ : Channel I B) (p : Law I) (ρ : State I) :=
  roof (penalized Φ p) ρ

theorem diag_prob_continuous (i : I) :
    Continuous fun x : PureVector I => diagProb x.state i := by
  have h := State.continuous_matrix.comp (PureVector.state_continuous (a := I))
  exact Complex.continuous_re.comp ((continuous_apply i).comp ((continuous_apply i).comp h))

theorem penalized_continuous (Φ : Channel I B) {p : Law I} (hp : ∀ i, 0 < p i) :
    Continuous (penalized Φ p) := by
  unfold penalized
  apply (signal_continuous Φ).add
  simp_rw [fun q => divergence_identity q p hp, shannon, neg_neg]
  exact (continuous_finsetSum _ fun i _ =>
    Real.continuous_mul_log.comp (diag_prob_continuous i)).sub
    (continuous_finsetSum _ fun i _ => (diag_prob_continuous i).mul continuous_const)

theorem outputRoof_le_kl (Φ : Channel I B) {p : Law I} (hp : ∀ i, 0 < p i) (ρ : State I) :
    outputRoof Φ ρ ≤ klRoof Φ p ρ := by
  apply le_roof (penalized_continuous Φ hp)
  intro J inst w x _ he
  have h := roof_le_mean (signal_continuous Φ) w x
  rw [he] at h
  exact h.trans (w.mean_mono fun i _ =>
    le_add_of_nonneg_right (divergence_nonneg (diagProb (x i).state) p hp))

/-- Exact cancellation of the diagonal logarithms in the scalar-reduction step. -/
theorem scalar_test (V : ReferenceIsometry I (B × E)) (y : PureVector (I × (D × F)))
    (hp : ∀ i, 0 < outcome y i) (hs : ScalarDominance V y) (L : CMatrix I →ₗ[ℝ] ℝ) :
    ∃ x : PureVector I, penalized V.outputChannel (outcome y) x + L x.state.matrix ≤
      jointEnt V y - retained y + L y.state.marginalA.matrix := by
  let d := fun i => Real.log (outcome y i)
  obtain ⟨C, hc, hrep⟩ := hermitian_cost (L - diagCost d)
  obtain ⟨x, hx⟩ := hs C hc
  refine ⟨x, ?_⟩
  rw [blockObjective, scalarObjective, hrep _ y.state.marginalA.pos.isHermitian,
    hrep _ x.state.pos.isHermitian, LinearMap.sub_apply, LinearMap.sub_apply,
    diagCost_apply, diagCost_apply, diag_eq_outcome] at hx
  rw [penalized, divergence_identity _ _ hp]
  unfold d shannon at hx
  unfold shannon
  linarith

/-- Inequality (S4), retaining the classical relative entropy in the roof. -/
theorem kl_bound (V : ReferenceIsometry I (B × E)) (y : PureVector (I × (D × F)))
    (hp : ∀ i, 0 < outcome y i) (hs : ScalarDominance V y) :
    klRoof V.outputChannel (outcome y) y.state.marginalA + retained y ≤ jointEnt V y :=
  le_sub_iff_add_le.mp
    (roof_le_of_tests (penalized_continuous _ hp) _ (scalar_test V y hp hs))

/-- Bound with the actual post-measurement mean for the second pair. -/
theorem retained_bound (V : ReferenceIsometry I (B × E)) (y : PureVector (I × (D × F)))
    (hp : ∀ i, 0 < outcome y i) (hs : ScalarDominance V y) :
    EF (V.applyPureVector y).state.marginalA + retained y ≤ jointEnt V y := by
  rw [apply_left, ← msw_roof]
  exact (add_le_add_left (outputRoof_le_kl V.outputChannel hp _) _).trans (kl_bound V y hp hs)

theorem pure_of_scalar (V : ReferenceIsometry I (B × E)) (y : PureVector (I × (D × F)))
    (hp : ∀ i, 0 < outcome y i) (hs : ScalarDominance V y) :
    PureBound (V.applyPureVector y) := by
  rw [PureBound, apply_right]
  exact (add_le_add le_rfl (EF_le_retained y)).trans (retained_bound V y hp hs)

end StrongAdditivity
