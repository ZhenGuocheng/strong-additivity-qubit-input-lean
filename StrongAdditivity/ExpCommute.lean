import StrongAdditivity.ScaledExp
import StrongAdditivity.CommutatorTrace
import StrongAdditivity.PairCoordinates

/-! # Passing a Hilbert–Schmidt commutator estimate through an exponential -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {r x y : ℝ}

theorem exp_half_ordered (hr : 0 < r) (hx : x/2 ≤ -Real.log r) (he : y ≤ x) :
    Real.exp (x/2) - Real.exp (y/2) ≤ r⁻¹ * (x-y) := by
  have hh : Real.exp (x/2) ≤ r⁻¹ := by
    rw [← Real.exp_log (inv_pos.mpr hr),Real.log_inv]
    exact Real.exp_le_exp.mpr hx
  have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y/2-x/2)) (Real.exp_pos (x/2)).le
  rw [← Real.exp_add,add_sub_cancel] at hl
  have h₁ := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr he)
  nlinarith only [hl,h₁,mul_nonneg (Real.exp_pos (x/2)).le (sub_nonneg.mpr he)]

theorem exp_half_gap (hr : 0 < r) (hx : x/2 ≤ -Real.log r) (hy : y/2 ≤ -Real.log r) :
    (Real.exp (x/2) - Real.exp (y/2))^2 ≤ (r⁻¹)^2 * (x-y)^2 := by
  rw [← mul_pow,← sq_abs,← sq_abs (r⁻¹ * _),abs_mul,abs_of_pos (inv_pos.mpr hr)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith : y/2 ≤ x/2))),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact exp_half_ordered hr hx h
  · rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith : x/2 ≤ y/2))),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact exp_half_ordered hr hy h

variable {A : Type} [Fintype A] [DecidableEq A] {L : CMatrix A}

theorem exp_comm_bound (hl : L.IsHermitian) (hr : 0 < r)
    (h : ‖L‖ ≤ -Real.log r) (M : CMatrix A) :
    HS (commMat (scaledExp L 1) M) ≤ r⁻¹ * HS (commMat L M) := by
  let U := hl.eigenvectorUnitary
  have he (i) : (hl.eigenvalues i)/2 ≤ -Real.log r := by
    linarith [(abs_le.mp (abs_eig_le hl h i)).2,norm_nonneg L]
  apply le_of_sq_le_sq _ (mul_nonneg (inv_nonneg.mpr hr.le) (HS_nonneg _))
  rw [mul_pow,HS_sq,HS_sq,← mixed_sq U U,← mixed_sq U U (commMat L M),mixed_self,
    mixed_self,commMat_frame,commMat_frame]
  unfold U
  rw [scaledExp_diag (hermitian_frame hl),hermitian_frame hl,hsSq_sum,hsSq_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [commMat_diag,commMat_diag,Complex.normSq_mul,Complex.normSq_mul,
    Complex.normSq_ofReal,Complex.normSq_ofReal,← sq,← sq,one_mul,one_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (exp_half_gap hr (he i) (he j)) (Complex.normSq_nonneg _)

end StrongAdditivity
