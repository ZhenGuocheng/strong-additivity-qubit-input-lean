import StrongAdditivity.Phases

/-!
# Scalar tests with diagonal costs

Separation in the space of probability vectors fixes all block masses in
the resulting ensemble. The argument includes boundary points of the simplex.
-/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Set

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

def diagC (d : I → ℝ) : CMatrix I := Matrix.diagonal fun i => (d i : ℂ)

def DiagonalDominance (V : ReferenceIsometry I (B × E))
    (y : PureVector (I × (D × F))) : Prop :=
  ∀ d : I → ℝ, ∃ x : PureVector I, blockObjective V (diagC d) y ≤ scalarObjective V (diagC d) x

omit [Fintype I] in
theorem diagC_herm (d : I → ℝ) : (diagC d).IsHermitian := by
  rw [diagC, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  simp

theorem charge_diag (d : I → ℝ) (ρ : State I) :
    charge (diagC d) ρ.matrix = ∑ i, diagProb ρ i * d i := by
  simp only [diagC, charge, Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.diagonal_mul,
    Complex.re_ofReal_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem charge_functional (L : (I → ℝ) →ₗ[ℝ] ℝ) (ρ : State I) :
    charge (diagC (fun i => L (Pi.single i 1))) ρ.matrix = L (diagProb ρ).weight := by
  rw [charge_diag]
  conv_rhs => rw [pi_eq_sum_univ' (diagProb ρ).weight, map_sum]
  simp only [map_smul, smul_eq_mul]

def scalarLoss (V : ReferenceIsometry I (B × E)) (x : PureVector I) :=
  signal V.outputChannel x - shannon (diagProb x.state)

theorem scalarLoss_continuous (V : ReferenceIsometry I (B × E)) :
    Continuous (scalarLoss V) := by
  unfold scalarLoss shannon
  exact (signal_continuous _).sub (continuous_finsetSum _ fun i _ =>
    Real.continuous_mul_log.comp (diag_prob_continuous i)).neg

theorem diagonal_test (V : ReferenceIsometry I (B × E)) (y : PureVector (I × (D × F)))
    (h : DiagonalDominance V y) (L : (I → ℝ) →ₗ[ℝ] ℝ) :
    ∃ z : PureVector I, scalarLoss V z + L (diagProb z.state).weight ≤
      jointEnt V y - shannon (outcome y) - retained y + L (outcome y).weight := by
  obtain ⟨z, hz⟩ := h (fun i => L (Pi.single i 1))
  rw [blockObjective, scalarObjective, charge_functional, charge_functional, diag_eq_outcome] at hz
  exact ⟨z, by unfold scalarLoss; linarith⟩

theorem diagonal_ensemble (V : ReferenceIsometry I (B × E)) (y : PureVector (I × (D × F)))
    (h : DiagonalDominance V y) :
    ∃ (J : Type) (_ : Fintype J) (w : Law J) (z : J → PureVector I),
      (∑ j, w j • (diagProb (z j).state).weight) = (outcome y).weight ∧
      ∑ j, w j * scalarLoss V (z j) ≤ jointEnt V y - shannon (outcome y) - retained y := by
  let p (x : PureVector I) := (diagProb x.state).weight
  have hp : Continuous p := continuous_pi (fun i => diag_prob_continuous i)
  have hf : ∃ t : ℝ, ((outcome y).weight, t) ∈
      convexHull ℝ (range fun x => (p x, scalarLoss V x)) := by
    let x := rootKet (outcome y)
    exact ⟨_, subset_convexHull ℝ _ ⟨x, Prod.ext (by simp [p, x]) rfl⟩⟩
  obtain ⟨t, ht, hl⟩ := hull_cost_le_of_tests
    (isCompact_hull (hp.prodMk (scalarLoss_continuous V))).isClosed hf (diagonal_test V y h)
  obtain ⟨J, inst, w, z, _, _, he⟩ := exists_sum_of_mem_hull ht
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
  exact ⟨J, inst, w, z, h₁, h₂.trans_le hl⟩

end StrongAdditivity
