import StrongAdditivity.TailIntegration
import StrongAdditivity.TraceEnvelope
import StrongAdditivity.LogarithmicSlope

/-! # Stretched exponential trace tails with constants independent of dimension -/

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

theorem tau_slope (hx : X.PosDef) (he : 0 ≤ E) (hb : 0 ≤ b)
    (h : gradient X E ≤ b • (1 : CMatrix A)) {R : ℝ} (hr : 2 ≤ R)
    (hd : DifferentiableAt ℝ (tau X E) R) :
    R ^ (1/64:ℝ) * tau X E R ≤ 16*b * (-R * deriv (tau X E) R) := by
  have hr' : 0 < R := by linarith
  have hn := smul_nonneg (inv_pos.mpr hr').le he
  have hf := hermitian_frame ((nonneg_iff_posSemidef.mp hn).isHermitian.sub hx.isHermitian)
  rw [tau_derivative hx.posSemidef.nonneg he hr' hf hd]
  have hi := support_slope hx he (inv_pos.mpr hr') (by rwa [← div_eq_mul_inv,div_le_one hr'])
    hb h hf
  rwa [Real.inv_rpow hr'.le,Real.rpow_neg hr'.le,inv_inv] at hi

theorem exponential_tau (hx : X.PosDef) (he : 0 ≤ E) (hb : 0 < b)
    (h : gradient X E ≤ b • (1 : CMatrix A)) {R : ℝ} (hr : 2 ≤ R) :
    excess X E R⁻¹ ≤ integratingFactor b 2 * Real.exp (-(4/b)*R^(1/64:ℝ)) * E.trace.re := by
  have hh := integrate_slope hb hr (tau_ac hx.posSemidef.nonneg he hr)
    (fun _ hr' _ hd => tau_slope hx he hb.le h hr' hd)
  have hl : tau X E 2 ≤ E.trace.re := (excess_le hx.posSemidef.nonneg he
    (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans (mul_le_of_le_one_left
      (nonneg_iff_posSemidef.mp he).trace_nonneg.1 (by norm_num))
  have hk := hh.trans (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le)
  rw [neg_mul,Real.exp_neg,mul_right_comm]
  exact (le_inv_mul_iff₀ (Real.exp_pos _)).mpr hk |>.trans_eq (mul_comm _ _)

theorem exponential_tail (hx : X.PosDef) (he : 0 ≤ E) (hb : 0 < b)
    (h : gradient X E ≤ b • (1 : CMatrix A)) {R : ℝ} (hr : 2 ≤ R) :
    (E - R • X)⁺.trace.re ≤ integratingFactor b 2 * R * Real.exp (-(4/b)*R^(1/64:ℝ)) *
      E.trace.re := by
  have hr' : 0 < R := by linarith
  have heq : E-R • X = R • (R⁻¹ • E-X) := by rw [smul_sub,smul_inv_smul₀ hr'.ne']
  rw [heq,CFC.posPart_smul_of_nonneg hr'.le,Matrix.trace_smul,Complex.smul_re,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (exponential_tau hx he hb h hr) hr'.le).trans_eq (by ring)

end StrongAdditivity.IntegralProbe
