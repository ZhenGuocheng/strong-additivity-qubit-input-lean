import StrongAdditivity.PhaseBase
import StrongAdditivity.MixVariation

/-! # A finite lower estimate on the support of one coefficient -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {A B D F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F] {a : ℝ}

theorem rescaled_gain {X T : CMatrix D} (hx : 0 ≤ X) (ht : 0 ≤ T)
    (ha : 0 < a) (ha' : a ≤ 1) :
    g (X+T) - g X + Real.log a * T.trace.re ≤ g (a • X+T) - g (a • X) := by
  have hu := add_nonneg hx (smul_nonneg (inv_nonneg.mpr ha.le) ht)
  have he : X+T = a • (X+a⁻¹ • T) + (1-a) • X := by
    rw [smul_add,smul_inv_smul₀ ha.ne']
    module
  have hc := g_convex hu hx ha.le (sub_nonneg.mpr ha') (by ring) he
  rw [show a • X+T = a • (X+a⁻¹ • T) by rw [smul_add,smul_inv_smul₀ ha.ne'],
    g_scale (nonneg_iff_posSemidef.mp hu).isHermitian,
    g_scale (nonneg_iff_posSemidef.mp hx).isHermitian, Matrix.trace_add,
    Complex.add_re,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,phi]
  have hh : a * Real.log a * (a⁻¹*T.trace.re) = Real.log a * T.trace.re := by
    field_simp
  linarith

theorem tensor_increment {M : CMatrix A} {X T : CMatrix D} {H : CMatrix (A × D)}
    (hm : 0 ≤ M) (hx : 0 ≤ X) (ht : 0 ≤ T) (ha : 0 < a) (ha' : a ≤ 1)
    (hl : M ⊗ₖ (a • X) ≤ H) :
    (g M + M.trace.re*Real.log a)*T.trace.re + M.trace.re*(g (X+T)-g X) ≤
      g (H + M ⊗ₖ T) - g H := by
  have hp := nonneg_iff_posSemidef.mp hm
  have hq := nonneg_iff_posSemidef.mp (smul_nonneg ha.le hx)
  have hr := nonneg_iff_posSemidef.mp ht
  apply le_trans _ (g_increment (hp.kronecker hq).nonneg hl (hp.kronecker hr).nonneg)
  rw [← Matrix.kronecker_add,g_tensor hp.isHermitian (hq.add hr).isHermitian,
    g_tensor hp.isHermitian hq.isHermitian,Matrix.trace_add,Complex.add_re]
  linarith only [mul_le_mul_of_nonneg_left (rescaled_gain hx ht ha ha') hp.trace_nonneg.1]

omit [DecidableEq B] [DecidableEq F] in
theorem full_mean {M : Matrix A B ℂ} {Y : Matrix D F ℂ}
    {V : Matrix (A × D) (B × F) ℂ} (W : Matrix D F ℂ) (t : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1) (hl : (M*Mᴴ) ⊗ₖ (a • (Y*Yᴴ)) ≤ V*Vᴴ) :
    G V + t^2 * ((G M + hsSq M * Real.log a)*hsSq W) +
      hsSq M * (g (Y*Yᴴ + t^2 • (W*Wᴴ))-G Y) ≤
      (G (V + t • (M ⊗ₖ W)) + G (V + (-t) • (M ⊗ₖ W)))/2 := by
  have ht := smul_nonneg (sq_nonneg t) (posSemidef_self_mul_conjTranspose W).nonneg
  have h := tensor_increment (posSemidef_self_mul_conjTranspose M).nonneg
    (posSemidef_self_mul_conjTranspose Y).nonneg ht ha ha' hl
  rw [Matrix.trace_smul,Complex.smul_re,smul_eq_mul,Matrix.kronecker_smul] at h
  apply le_trans _ (G_mean V _ t)
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul]
  unfold hsSq G
  linarith

end StrongAdditivity.IntegralProbe
