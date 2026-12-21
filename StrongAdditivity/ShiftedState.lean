import StrongAdditivity.OptimalPhase

/-! # Phase optimality survives the addition of a scalar identity -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]

def shiftedState (ρ : State A) {ε : ℝ} (hε : 0 ≤ ε) : State A where
  matrix := (1 + ε * Fintype.card A)⁻¹ • (ρ.matrix + ε • (1 : CMatrix A))
  pos := (ρ.pos.add (Matrix.PosSemidef.one.smul hε)).smul (by positivity)
  trace_eq_one := by
    have hc : (1 + ε * Fintype.card A : ℝ) ≠ 0 := by positivity
    rw [Matrix.trace_smul, Matrix.trace_add, ρ.trace_eq_one, Matrix.trace_smul, Matrix.trace_one]
    simp only [Complex.real_smul]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast hc)

theorem g_shifted (ρ : State A) {ε : ℝ} (hε : 0 ≤ ε) :
    g (ρ.matrix + ε • (1 : CMatrix A)) =
      phi (1 + ε * Fintype.card A) - (1 + ε * Fintype.card A) * entropy (shiftedState ρ hε) := by
  rw [← g_scaled_state]
  have hc : (1 + ε * Fintype.card A : ℝ) ≠ 0 := by positivity
  rw [shiftedState, smul_inv_smul₀ hc]

theorem shifted_comparison (x : PureVector Slot) {ε : ℝ} (hε : 0 ≤ ε) :
    Dominates (1 - (shiftedState (triangleState (signedPartner x)) hε).matrix)
      (1 - (shiftedState (triangleState x) hε).matrix) := by
  intro i j
  by_cases h : i = j
  · subst j
    have he : (1 - (shiftedState (triangleState (signedPartner x)) hε).matrix) i i =
        (1 - (shiftedState (triangleState x) hε).matrix) i i := by
      simp only [shiftedState, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, triangle_diag]
    rw [he, (complement_entry _ _).1]
    refine ⟨?_, (complement_entry _ _).2⟩
    rw [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re]
    exact le_rfl
  have hs := triangle_comparison x i j
  simp only [Matrix.sub_apply, Matrix.one_apply_ne h, zero_sub, norm_neg, Complex.neg_re,
    Complex.neg_im, neg_eq_zero] at hs
  simp only [shiftedState, Matrix.sub_apply, Matrix.one_apply_ne h, zero_sub,
    Matrix.smul_apply, Matrix.add_apply, smul_zero, add_zero, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (1 + ε * Fintype.card Tri)⁻¹ by positivity),
    Complex.neg_re, Complex.smul_re, Complex.neg_im, Complex.smul_im, smul_eq_mul, hs.2, mul_zero,
    neg_zero, and_true, ← mul_neg]
  exact mul_le_mul_of_nonneg_left hs.1 (by positivity)

theorem shifted_phase (x : PureVector Slot) {ε : ℝ} (hε : 0 ≤ ε) :
    g ((triangleState x).matrix + ε • (1 : CMatrix Tri)) ≤
      g ((triangleState (signedPartner x)).matrix + ε • (1 : CMatrix Tri)) := by
  rw [g_shifted _ hε, g_shifted _ hε]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (entropy_of_moments _ _ fun n => ((shifted_comparison x hε).pow n).trace) (by positivity)) _

end StrongAdditivity
