import StrongAdditivity.SchurDiagonal
import StrongAdditivity.LogDeterminant
import StrongAdditivity.TrialIntegrand
import StrongAdditivity.CfcIntertwine

/-! # Trace comparison for the fourth-power error -/

noncomputable section
namespace StrongAdditivity.Shear
open QIT Matrix
open MeasureTheory Filter Topology Set
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A] {Z X Y : CMatrix A}
    {d : A → ℝ} {x y s t r b h z : ℝ}

theorem trace_sq_mono (hp : 0 ≤ X) (h : X ≤ Y) : (X*X).trace.re ≤ (Y*Y).trace.re := by
  have hh := trPair_mono hp h
  rw [trPair_comm X Y] at hh
  exact hh.trans (trPair_mono (hp.trans h) h)

theorem order_root (d : A → ℝ) (hz : 0 < z) :
    z • (invRoot d 1 z * invRoot d 1 z) ≤ 1 := by
  rw [inv_sq d 1 hz,realDiag_smul,← realDiag_one A]
  apply realDiag_mono
  intro i
  rw [← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))

def majorant (d : A → ℝ) (b z : ℝ) :=
  invRoot d b z * (realDiag d * realDiag d) * invRoot d b z

theorem majorant_trace (d : A → ℝ) (b : ℝ) (hz : 0 < z) :
    (majorant d b z * majorant d b z).trace.re = ∑ i, major b ((d i)^2) z := by
  have he : majorant d b z = realDiag (fun i => (d i)^2/(b^2*(d i)^2+z)) := by
    rw [majorant,invRoot,realDiag_mul,realDiag_mul,realDiag_mul]
    congr 1
    funext i
    rw [show ∀ u v : ℝ, u * (v*v) * u = v^2 * u^2 from fun u v => by ring,
      inv_pow,Real.sq_sqrt (by positivity),div_eq_mul_inv]
  rw [he,realDiag_mul]
  rw [Six.diag_trace (identity_frame _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sq,div_pow,major]

theorem majorant_scale (d : A → ℝ) (b r : ℝ) (hz : 0 < z) :
    ((r • majorant d b z)*(r • majorant d b z)).trace.re =
      r^2 * ∑ i, major b ((d i)^2) z := by
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,trace_smul,Complex.smul_re,smul_eq_mul,
    majorant_trace d b hz]

end StrongAdditivity.Shear
