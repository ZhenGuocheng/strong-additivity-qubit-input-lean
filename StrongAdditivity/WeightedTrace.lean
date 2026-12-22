import StrongAdditivity.TracePair
import StrongAdditivity.LabelLifts

/-! # The weighted trace and the interpolation between its first two norms -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A] {X Y Z D V : CMatrix A} {b : ℝ}

def weightedTrace (D X : CMatrix A) := ((D*D)*X).trace
def weightedOne (D X : CMatrix A) := traceNorm (X*D*D)
def weightedTwo (D X : CMatrix A) := HS (X*D)

omit [DecidableEq A] in
theorem weighted_cyclic (h : D*X = X*D) (Y : CMatrix A) :
    weightedTrace D (X*Y) = weightedTrace D (Y*X) := by
  rw [weightedTrace,weightedTrace,← Matrix.mul_assoc,Matrix.mul_assoc D D X,h,
    ← Matrix.mul_assoc D X,h,Matrix.mul_assoc X,Matrix.mul_assoc X,Matrix.trace_mul_comm X,
    Matrix.mul_assoc]

theorem weighted_identity (h : D.IsHermitian) :
    (weightedTrace D 1).re = HS D ^ 2 := by
  rw [weightedTrace,Matrix.mul_one,HS_sq,hsSq,h.eq]

omit [DecidableEq A] in
theorem weighted_two_sq (h : D.IsHermitian) (X : CMatrix A) :
    weightedTwo D X ^ 2 = (weightedTrace D (Xᴴ * X)).re := by
  rw [weightedTwo,HS_sq,hsSq,Matrix.conjTranspose_mul,h.eq,weightedTrace,
    Matrix.mul_assoc X,Matrix.trace_mul_comm X]
  simp only [Matrix.mul_assoc]

theorem weighted_pos (h : D.IsHermitian) (hx : 0 ≤ X) (hc : D * X = X * D) :
    weightedOne D X = (weightedTrace D X).re := by
  have hp : 0 ≤ X * D * D := by
    rw [← hc,← h.eq]
    simpa only [h.eq] using ((nonneg_iff_posSemidef.mp hx).conjTranspose_mul_mul_same D).nonneg
  rw [weightedOne,traceNorm_posSemidef_eq_trace_re _ (nonneg_iff_posSemidef.mp hp),
    weightedTrace,Matrix.mul_assoc,Matrix.trace_mul_comm]

theorem trace_pair_op (X Y : CMatrix A) :
    (X * Y).trace.re ≤ ‖Y‖ * traceNorm X := by
  by_cases h : Y = 0
  · simp [h]
  have hp := norm_pos_iff.mpr h
  have hy : ‖(‖Y‖⁻¹ : ℝ) • Y‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']
  have hg := op_square hy.le
  rw [one_pow,one_smul] at hg
  have hh := traceNorm_variational_contraction_abs_trace_le X _ hg
  apply le_of_mul_le_mul_left _ (inv_pos.mpr hp)
  rw [inv_mul_cancel_left₀ hp.ne']
  apply le_trans _ hh
  rw [Matrix.mul_smul,Matrix.trace_smul,← smul_eq_mul,← Complex.smul_re]
  exact Complex.re_le_norm _

theorem weighted_interpolation (h : D.IsHermitian) (X : CMatrix A) :
    weightedTwo D X ^ 2 ≤ ‖X‖ * weightedOne D X := by
  have he := trace_pair_op (X*D*D) Xᴴ
  rw [Matrix.l2_opNorm_conjTranspose,Matrix.mul_assoc X D D,Matrix.mul_assoc,
    Matrix.trace_mul_comm X,Matrix.mul_assoc] at he
  rw [weighted_two_sq h,weightedTrace,weightedOne,Matrix.mul_assoc X D D]
  exact he

end StrongAdditivity
