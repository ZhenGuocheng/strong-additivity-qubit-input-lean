import StrongAdditivity.PositiveSupport
import StrongAdditivity.PositiveDirection
import StrongAdditivity.GradientSlab

/-! # Two Cauchy inequalities and the lower bound for the supporting slope -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X E T H : CMatrix A} {s r L : ℝ}
variable {z b t w : ℝ}
variable {U : BasisU A} {d : A → ℝ}

theorem log_eigen_lower (hx : X.PosDef) (ht : 0 ≤ T) (hf : inFrame U (T-X) = realDiag d)
    (i : A) (hi : 0 < d i) :
    d i ≤ 4 * expectation U i T * expectation U i (logInc X T) := by
  obtain ⟨hj,he⟩ := green_integral hx ht (atom U i)
  have hb := slab_lower (hj.const_mul (4 * expectation U i T))
    (fun _ hz => mul_nonneg (mul_nonneg (by norm_num) (expectation_nonneg U i ht))
      (trPair_nonneg (atom_nonneg U i) (green_gap_nonneg hx.posSemidef.nonneg ht hz)))
    le_rfl hi.le (c := 1) (by
      intro z hz
      rw [atom_test]
      exact green_eigen_lower hx.posSemidef.nonneg ht hf i hz.1 hz.2)
  rwa [sub_zero,mul_one,integral_const_mul,he,atom_test] at hb

theorem trace_log_lower (hx : X.PosDef) (ht : 0 ≤ T) (hf : inFrame U (T-X) = realDiag d) :
    (T-X)⁺.trace.re ^ 2 ≤ 4 * trPair (activeCut U d) T * trPair (T-X)⁺ (logInc X T) := by
  have he := positive_frame hf
  rw [← expectation_sum U,active_pair,diag_pair he,Finset.mul_sum _ _ (4:ℝ)]
  simp_rw [expectation_diag U _ he]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    split
    · exact mul_nonneg (by norm_num) (expectation_nonneg U i ht)
    · simp
  · intro i _
    exact mul_nonneg (by split <;> positivity) (expectation_nonneg U i (logInc_nonneg hx ht))
  · intro i _
    by_cases hi : 0 < d i
    · simp only [hi,↓reduceIte]
      nlinarith only [mul_le_mul_of_nonneg_left (log_eigen_lower hx ht hf i hi) hi.le]
    · simp [hi]

theorem support_slope (hx : X.PosDef) (he : 0 ≤ E) (hs : 0 < s) (hs' : 2*s ≤ 1)
    (hb : 0 ≤ b) (h : gradient X E ≤ b • (1 : CMatrix A))
    (hf : inFrame U (s • E-X) = realDiag d) :
    s ^ (-(1/64):ℝ) * excess X E s ≤ 16*b * (s * trPair (activeCut U d) E) := by
  have ht := smul_nonneg hs.le he
  have hn := trPair_nonneg (active_effect U d).1 ht
  have hl := tau_bound hx he (CFC.posPart_nonneg (s • E-X)) hs hs' h
  have hh := trace_log_lower hx ht hf
  rw [← trPair_smul]
  rcases (excess_nonneg X E s).eq_or_lt with ha|ha
  · rw [← ha,mul_zero]
    exact mul_nonneg (by positivity) hn
  apply le_of_mul_le_mul_right _ ha
  unfold excess
  calc
    _ = s ^ (-(1/64):ℝ) * (s • E-X)⁺.trace.re ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hs.le _)
    _ = 4 * trPair (activeCut U d) (s • E) *
        (s ^ (-(1/64):ℝ) * trPair (s • E-X)⁺ (logInc X (s • E))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (mul_nonneg (by norm_num) hn)
    _ = _ := by ring

end StrongAdditivity.IntegralProbe
