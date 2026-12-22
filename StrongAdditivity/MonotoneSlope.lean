import StrongAdditivity.AuxiliarySlope

/-! # Comparison with a possibly singular increment -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

theorem rate_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ rate x y := by
  refine div_nonneg ?_ (sq_nonneg _)
  have he := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at he
  rw [sub_mul,mul_inv_cancel₀ hx.ne',← div_eq_mul_inv]
  linarith

theorem lm_mono {x y u v : ℝ} (hy : 0 < y) (hxy : y < x)
    (huv : v < u) (hx : x ≤ u) (hv : y ≤ v) :
    lm x y ≤ lm u v := by
  apply le_trans (b := lm u y)
  · apply increasing_between (f := fun t => lm t y) hx
    intro t ht
    have h := hxy.trans_le ht.1
    exact ⟨_,lm_deriv (hy.trans h) hy h.ne',rate_nonneg (hy.trans h) hy⟩
  rw [lm_symm u y,lm_symm u v]
  apply increasing_between (f := fun t => lm t u) hv
  intro t ht
  have h := ht.2.trans_lt huv
  have ht' := hy.trans_le ht.1
  exact ⟨_,lm_deriv ht' (ht'.trans h) h.ne,rate_nonneg ht' (ht'.trans h)⟩

variable {T R : Q}
theorem reserve_inc (ht : Reg T) (hr : cone R) (hw : Reg (T+R)) :
    reserve T + massQ R ≤ reserve (T+R) := by
  obtain ⟨h1,h2⟩ := eigen_mono T hr
  have hc := correction_mono ht.pos ht.lt hw.lt h1 h2
  have hl := lm_mono ht.pos ht.lt hw.lt h1 h2
  rw [reserve,reserve,denom_eq ht.pos ht.lt,denom_eq hw.pos hw.lt,rad_sum,rad_sum,
    show massQ (T+R) = massQ T + massQ R from rfl]
  linarith

theorem omega_inc (ht : Reg T) (hr : cone R) (hm : 0 < massQ R)
    (hw : Reg (T+R)) (H : Q) : omega T H ≤ omega (T+R) H := by
  have he : wedge R H ^ 2 / massQ R ≤ base R H := by
    rw [div_le_iff₀ hm]
    have hb : base R H * massQ R - wedge R H ^ 2 =
        (massQ R * massQ H + dot R H)^2 +
          (massQ R ^ 2 - rad R ^ 2) * (off H ^ 2 + diff H ^ 2) := by
      rw [base]
      have h := split_sq R H
      rw [rad_sq H] at h
      linear_combination - h
    have hn := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (rad_nn R) hr 2))
      (add_nonneg (sq_nonneg (off H)) (sq_nonneg (diff H)))
    linarith only [hb,hn,sq_nonneg (massQ R * massQ H + dot R H)]
  rw [omega,omega,base_add,wedge_add]
  linarith only [he,weighted_sq ht.reserve_pos hm (reserve_inc ht hr hw)
    (wedge T H) (wedge R H)]

theorem slope_le (ht : Reg T) (hr : cone R) (hm : 0 < massQ R)
    (hw : Reg (T+R)) :
    off (response (T+R) axis) ≤ off (response T axis) := by
  let H := response (T+R) axis
  have h1 : off H = curvature (T+R) axis := by
    rw [← axis_pair]
    exact response_eval hw _
  have h2 := omega_inc ht hr hm hw H
  have h3 := response_bound ht axis H
  rw [axis_pair] at h3
  have h4 := response_eval ht axis
  rw [axis_pair] at h4
  have h5 : omega (T+R) H = curvature (T+R) axis := response_energy hw _
  change off H ≤ _
  linarith only [h1,h2,h3,h4,h5]

end StrongAdditivity.Bloch
