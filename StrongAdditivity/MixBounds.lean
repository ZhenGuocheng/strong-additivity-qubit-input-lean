import StrongAdditivity.EntropyOrder
import StrongAdditivity.LinkPenalty

/-! # Size and monotonicity of the truncated penalties -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]
    {X E : CMatrix A} {r p q : ℝ}

theorem g_average (hx : 0 ≤ X) (he : 0 ≤ E) (hr : 0 < r) :
    g (X + r • E) ≤ g X + r*g E + Real.log (1+r) * (X.trace.re + r*E.trace.re) := by
  have ha : 0 < 1+r := by positivity
  have hb : 0 < (1+r)⁻¹ := by positivity
  have h := g_convex hx he hb.le (mul_nonneg hb.le hr.le)
    (by rw [← mul_one (1+r)⁻¹, mul_assoc,one_mul,← mul_add,inv_mul_cancel₀ ha.ne'] :
      (1+r)⁻¹ + (1+r)⁻¹*r = 1)
    (show (1+r)⁻¹ • (X + r • E) = _ by rw [smul_add,mul_smul])
  rw [g_scale (nonneg_iff_posSemidef.mp (add_nonneg hx (smul_nonneg hr.le he))).isHermitian,
    phi, Real.log_inv, Matrix.trace_add, Complex.add_re, Matrix.trace_smul, Complex.smul_re,
    smul_eq_mul] at h
  apply le_of_mul_le_mul_left _ hb
  linarith

theorem mixGain_le (hx : 0 ≤ X) (he : 0 ≤ E) (hr : 0 < r) (hr' : r ≤ 1) :
    mixGain X (r • E) ≤ 2*√r * (X.trace.re + E.trace.re) := by
  have hx' : 0 ≤ X.trace.re := (nonneg_iff_posSemidef.mp hx).trace_nonneg.1
  have he' : 0 ≤ E.trace.re := (nonneg_iff_posSemidef.mp he).trace_nonneg.1
  have hl : Real.log (1+r) ≤ 2*√r := by
    have h : r ≤ √r := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt hr.le]
      rw [sq]
      exact mul_le_of_le_one_right hr.le hr'
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+r)]
  have hm : r * (Real.log (1+r) - Real.log r) ≤ 2*√r :=
    (mul_le_mul_of_nonneg_left (sub_le_sub (Real.log_le_log (by positivity)
      (by linarith : 1+r ≤ 4)) le_rfl) hr.le).trans (log_budget hr hr')
  rw [mixGain, g_scale (nonneg_iff_posSemidef.mp he).isHermitian, phi]
  linarith only [g_average hx he hr, mul_le_mul_of_nonneg_right hl hx',
    mul_le_mul_of_nonneg_right hm he']

theorem linkPenalty_nonneg (hx : 0 ≤ X) (he : 0 ≤ E) (hp : 0 < p) (hq : 0 < q)
    (N : ℕ) : 0 ≤ linkPenalty p q N X E := by
  refine Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) ?_
  have h := pow_nonneg hp.le k
  exact add_nonneg (mixGain_nonneg hx (smul_nonneg h he)) (mixGain_nonneg he (smul_nonneg h hx))

theorem linkPenalty_mono (hx : 0 ≤ X) (he : 0 ≤ E) (hp : 0 < p) (hq : 0 < q)
    {N M : ℕ} (h : N ≤ M) : linkPenalty p q N X E ≤ linkPenalty p q M X E := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun k _ _ =>
    mul_nonneg (by positivity) ?_
  have hk := pow_nonneg hp.le k
  exact add_nonneg (mixGain_nonneg hx (smul_nonneg hk he)) (mixGain_nonneg he (smul_nonneg hk hx))

theorem linkPenalty_le (hx : 0 ≤ X) (he : 0 ≤ E) (hp : 0 < p) (hp' : p < 1)
    (hq : √p < q) (N : ℕ) :
    linkPenalty p q N X E ≤ (1-√p/q)⁻¹ * (4 * (X.trace.re + E.trace.re)) := by
  have hq₀ := (Real.sqrt_pos.mpr hp).trans hq
  have hx' : 0 ≤ X.trace.re := (nonneg_iff_posSemidef.mp hx).trace_nonneg.1
  have he' : 0 ≤ E.trace.re := (nonneg_iff_posSemidef.mp he).trace_nonneg.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (geom_bound (by positivity : 0 ≤ √p/q)
    ((div_lt_one hq₀).mpr hq) N) (by positivity))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  have ha := pow_le_one₀ hp.le hp'.le (n := k)
  have hb := pow_pos hp k
  have hh := add_le_add (mixGain_le hx he hb ha) (mixGain_le he hx hb ha)
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (q^k)⁻¹)).trans_eq ?_
  have hs : √(p^k) = (√p)^k := by
    apply (Real.sqrt_eq_iff_mul_self_eq hb.le (by positivity)).mpr
    rw [← mul_pow, Real.mul_self_sqrt hp.le]
  rw [hs, div_pow, div_eq_mul_inv]
  ring

end StrongAdditivity
