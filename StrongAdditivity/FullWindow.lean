import StrongAdditivity.PenaltyDensity
import StrongAdditivity.CutWindow

/-! # The relation between the cutoff, interval, and both step sizes -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

def fullWindow (r : ℝ) := -(16 * Real.log r)

variable {r t : ℝ}

theorem fullWindow_nonneg (hr : 0 < r) (hr' : r ≤ 1) : 0 ≤ fullWindow r :=
  neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.log_nonpos hr.le hr'))

theorem fullWindow_tail (hr : 0 < r) : Real.exp (-(fullWindow r/4)) = r^4 := by
  rw [fullWindow,show -(-(16*Real.log r)/4) = (4:ℕ) * Real.log r by push_cast; ring,
    Real.exp_nat_mul,Real.exp_log hr]

theorem fullWindow_range (hr : 0 < r) (ht : |t| ≤ fullWindow r) :
    r^16 ≤ Real.exp t ∧ Real.exp t ≤ (r^16)⁻¹ := by
  have ha : Real.exp (-fullWindow r) = r^16 := by
    rw [fullWindow,neg_neg,show (16:ℝ) = (16:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hr]
  have hb : Real.exp (fullWindow r) = (r^16)⁻¹ := by rw [← ha,Real.exp_neg,inv_inv]
  exact ⟨ha.symm.trans_le (Real.exp_le_exp.mpr (abs_le.mp ht).1),
    (Real.exp_le_exp.mpr (abs_le.mp ht).2).trans_eq hb⟩

theorem fullWindow_budget (hr : 0 < r) (hr' : r ≤ 1) (ht : |t| ≤ fullWindow r) :
    1 + Real.exp t ≤ 2 * (r^16)⁻¹ := by
  have hh := (fullWindow_range hr ht).2
  have he := one_le_inv₀ (pow_pos hr 16) |>.mpr (pow_le_one₀ hr.le hr')
  linarith


theorem fullWindow_ratio (r : ℝ) : fullWindow r = (8/3) * window r := by
  rw [fullWindow,window]
  ring

theorem parameter_scales (hr : 0 < r) (hr' : r ≤ 1) :
    fullWindow r = |Real.log (cutoff r)|/8 ∧ (r^32)^4 = cutoff r ∧
    (r^64)^2 = cutoff r ∧ (r^112)^8 = (cutoff r)^7 := by
  rw [fullWindow,cutoff,abs_of_nonpos (Real.log_nonpos (by positivity)
    (pow_le_one₀ hr.le hr')),Real.log_pow]
  push_cast
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem moderate_fullWindow {s : DecayScale} {p : ℕ → ℝ}
    (hw : s.Moderate (fun j => window (p j))) :
    s.Moderate (fun j => fullWindow (p j)) := by
  simp_rw [fullWindow_ratio]
  exact (DecayScale.Moderate.const s _).mul hw

end StrongAdditivity.IntegralProbe
