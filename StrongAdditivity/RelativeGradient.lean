import StrongAdditivity.GramEnvelope
import StrongAdditivity.LogOrder

/-! # A uniform estimate after centering at a common positive reference -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]

def centered (P : CMatrix A) (X : Matrix A B ℂ) := gamma X - cfc Real.log P * X

theorem shift_bound {P H : CMatrix A} (hp : P.PosDef) (hh : H.PosDef)
    (X : Matrix A B ℂ) (hl : X * Xᴴ ≤ H)
    {t : ℝ} (ht : 0 ≤ t) (hu : H - X * Xᴴ ≤ (5 * t) • P) :
    HS (cfc Real.log H * X - gamma X) ≤ 3 * √t * √P.trace.re := by
  have h := (gamma_shift _ hh hl).trans (trace_mono_re hu)
  rw [Matrix.trace_smul, Complex.smul_re, smul_eq_mul] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [HS_sq, mul_pow, mul_pow, Real.sq_sqrt ht, Real.sq_sqrt hp.posSemidef.trace_nonneg.1]
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hp.posSemidef.trace_nonneg.1)

theorem gamma_relative {P : CMatrix A} (hp : P.PosDef)
    {X Z : Matrix A B ℂ} (hx : X * Xᴴ ≤ P) (hz : Z * Zᴴ ≤ P)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    HS (centered P (X + t • Z) - centered P X) ≤ 8 * √t * √P.trace.re := by
  let Y := X + t • Z
  let H := X * Xᴴ + (3 * t) • P
  have hp₀ := hp.posSemidef.nonneg
  have hx₀ := (posSemidef_self_mul_conjTranspose X).nonneg
  have hh : H.PosDef := PosDef.posSemidef_add (posSemidef_self_mul_conjTranspose X)
    (hp.smul (by positivity : 0 < 3 * t))
  have h1 : t • P ≤ H := by
    unfold H
    exact le_add_of_nonneg_of_le hx₀ (smul_le_smul_of_nonneg_right (by linarith) hp₀)
  have h2 : H ≤ (4 : ℝ) • P := by
    have hc : (4 : ℝ) • P = P + (3 : ℝ) • P := by
      rw [show (4:ℝ) = 1 + 3 by norm_num, add_smul, one_smul]
    rw [hc]
    exact add_le_add hx (smul_le_smul_of_nonneg_right (by linarith) hp₀)
  have ha := shift_bound hp hh X
    (le_add_of_nonneg_right (smul_nonneg (by positivity : 0 ≤ 3*t) hp₀)) ht.le
    (by unfold H; rw [add_sub_cancel_left]; exact smul_le_smul_of_nonneg_right (by linarith) hp₀)
  obtain ⟨hy,hy'⟩ := gram_close hx hz ht.le ht'
  have hb := shift_bound hp hh Y hy ht.le (by
    rw [sub_le_iff_le_add, add_comm]
    unfold H Y
    apply le_trans (add_le_add hy' le_rfl)
    rw [add_assoc, ← add_smul, show 2*t+3*t=5*t by ring])
  let L := cfc Real.log H - cfc Real.log P
  have hc : HS (t • (L * Z)) ≤ 2 * √t * √P.trace.re := by
    have hz' : HS Z ≤ √P.trace.re := by
      rw [HS_sqrt]
      exact Real.sqrt_le_sqrt (trace_mono_re hz)
    rw [HS_smul, abs_of_pos ht]
    refine (mul_le_mul_of_nonneg_left (HS_log_order hp hh ht ht' (by norm_num) h1 h2 Z)
      ht.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (log_budget ht ht') hz' (HS_nonneg _) (by positivity)
  have eq : centered P Y - centered P X =
      (cfc Real.log H * X - gamma X) + t • (L * Z) - (cfc Real.log H * Y - gamma Y) := by
    unfold centered L
    rw [show Y = X + t • Z from rfl]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.sub_mul, smul_sub]
    abel
  change HS (centered P Y - centered P X) ≤ _
  rw [eq]
  refine (HS_sub _ _).trans ((add_le_add ((HS_add _ _).trans (add_le_add ha hc)) hb).trans ?_)
  exact le_of_eq (by ring)

end StrongAdditivity
