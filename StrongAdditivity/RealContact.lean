import StrongAdditivity.TraceModel

/-! # Identification of the constant and linear terms at a real maximum -/

noncomputable section
namespace StrongAdditivity.Reflection
open Polynomial Matrix Filter Topology
open scoped Matrix.Norms.Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open Complex
open scoped ComplexOrder
variable {κ : Type} [Fintype κ] [DecidableEq κ]
    {A B : Matrix ι ι ℂ} {C D : Matrix κ κ ℂ} {k m n : ℝ}

def tariff (k m n : ℝ) (z : ℂ) := (k : ℂ) + z * m + z^2 * n

theorem tariff_re (k m n : ℝ) (z : ℂ) :
    (tariff k m n z).re = k + z.re * m + (z^2).re * n := by
  simp only [tariff,add_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]

theorem err_small (K : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w in 𝓝 (0 : ℂ), K * logError w ≤ ε * ‖w‖ := by
  have h : Continuous (fun w : ℂ => K * (‖w‖ + |‖w‖ * Real.log ‖w‖|)) :=
    continuous_const.mul (continuous_norm.add (Real.continuous_mul_log.comp continuous_norm).abs)
  filter_upwards [h.continuousAt.eventually
    (gt_mem_nhds (show K * (‖(0 : ℂ)‖ + |‖(0 : ℂ)‖ * Real.log ‖(0 : ℂ)‖|) < ε by
      simpa using he))] with w hw
  rw [abs_mul,abs_of_nonneg (norm_nonneg _)] at hw
  unfold logError
  linarith [mul_le_mul_of_nonneg_right hw.le (norm_nonneg w)]

theorem slope_forced {b K : ℝ}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), t * b ≤ K * logError (ofReal t)) : b = 0 := by
  by_contra hb
  have hp := half_pos (abs_pos.mpr hb)
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), t * b ≤ |b|/2 * |t| := by
    have ht : Tendsto ofReal (𝓝 (0 : ℝ)) (𝓝 0) := by simpa using continuous_ofReal.tendsto 0
    filter_upwards [h, ht.eventually (err_small K hp)] with t ht' h'
    simpa only [norm_real,Real.norm_eq_abs] using ht'.trans h'
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0 : ℝ))
  obtain ⟨t,ht,ht1,ht2⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    ((h1.and (hn.eventually h1)).filter_mono nhdsWithin_le_nhds)).exists
  rw [abs_neg] at ht2
  rcases lt_or_gt_of_ne hb with h|h
  · rw [abs_of_neg h,abs_of_pos ht] at ht2
    nlinarith
  · rw [abs_of_pos h,abs_of_pos ht] at ht1
    nlinarith

structure Touch (A B : Matrix ι ι ℂ) (C D : Matrix κ κ ℂ) (k m n : ℝ) : Prop where
  left : A.IsHermitian
  right : B.IsHermitian
  first : C.PosSemidef
  second : D.PosSemidef
  same : ∀ z : ℂ, ((pencil A B z)^2).trace = ((pencil C D z)^2).trace
  contact : disparity A B C D 0 = k
  bound : ∀ t : ℝ, disparity A B C D t ≤ k + t*m + t^2*n

theorem Touch.split (h : Touch A B C D k m n) (z : ℂ) :
    disparity A B C D z = centered A B z 1 - centered C D z 1 := by
  rw [centered,centered,center_sum,center_sum,one_smul,one_smul,h.same,disparity]
  ring

theorem Touch.const_eq (h : Touch A B C D k m n) (P : TraceModel A B) (Q : TraceModel C D) :
    P.a - Q.a = k := by rw [← P.base,← Q.base,← h.split,h.contact]

theorem Touch.slope (h : Touch A B C D k m n) (P : TraceModel A B) (Q : TraceModel C D) :
    P.b - Q.b = m := by
  have ht : Tendsto ofReal (𝓝 (0 : ℝ)) (𝓝 0) := by simpa using continuous_ofReal.tendsto 0
  apply sub_eq_zero.mp
  apply slope_forced (K := P.c + Q.c + |n|)
  filter_upwards [ht.eventually P.near, ht.eventually Q.near] with t hp hq
  have hh := h.bound t
  rw [h.split] at hh
  have h1 := hp.1
  have h2 := hq.2 h.first h.second (by simp)
  rw [ofReal_re] at h1 h2
  have hn : t^2 ≤ logError t := by simpa [sq] using logError_ge (ofReal t)
  have h3 := (mul_le_mul_of_nonneg_left hn (abs_nonneg n))
  linarith only [h.const_eq P Q,hh,h1,h2,h3,mul_le_mul_of_nonneg_left
    (le_abs_self n) (sq_nonneg t)]

end StrongAdditivity.Reflection
