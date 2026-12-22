import StrongAdditivity.LogResponse

/-! # Strict decrease of the auxiliary logarithmic slope at a stationary point -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

def axis : Q := (0,1,0)

theorem axis_pair (H : Q) : pair axis H = off H := by
  simp [axis,pair,massQ,dot,off,diff]

theorem support_strict {k : ℝ} {R H : Q} (hk : 0 < k) (hr : rad R < massQ R)
    (hx : 0 ≤ off R) (hh : off H ≠ 0) : 0 < support k R H := by
  have hm := (rad_nn R).trans_lt hr
  have he : massQ R ≤ allowance k R := le_add_of_nonneg_right (div_nonneg hx hk.le)
  apply sub_pos.mpr
  apply lt_of_le_of_lt (div_le_div_of_nonneg_left (sq_nonneg _) hm he)
  rw [div_lt_iff₀ hm]
  have hb : base R H * massQ R - wedge R H ^ 2 =
      (massQ R * massQ H + dot R H)^2 +
        (massQ R ^ 2 - rad R ^ 2) * (off H ^ 2 + diff H ^ 2) := by
    rw [base]
    have h := split_sq R H
    rw [rad_sq H] at h
    linear_combination - h
  have hn := mul_pos (sub_pos.mpr (sq_lt_sq' (by linarith [rad_nn R]) hr))
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hh) (sq_nonneg (diff H)))
  linarith only [hb,hn,sq_nonneg (massQ R * massQ H + dot R H)]

theorem slope_strict {T R : Q} (ht : Reg T) (hr : rad R < massQ R)
    (hx : 0 ≤ off R) (hk : kappa (T+R) = kappa T) :
    off (response (T+R) axis) < off (response T axis) := by
  have hw := ht.add hr.le hx
  let H := response (T+R) axis
  have he : off H = curvature (T+R) axis := by
    rw [← axis_pair]
    exact response_eval hw _
  have hp : 0 < off H := he.symm ▸ curvature_positive hw axis (by simp [axis,off])
  have h1 := support_strict ht.kappa_pos hr hx hp.ne'
  have hm := (rad_nn R).trans_lt hr
  have h2 := omega_difference ht hr.le hw hk
    (add_pos_of_pos_of_nonneg hm (div_nonneg hx ht.kappa_pos.le)) H
  have h3 := response_bound ht axis H
  rw [axis_pair] at h3
  have h4 := response_eval ht axis
  rw [axis_pair] at h4
  have h5 : omega (T+R) H = curvature (T+R) axis := response_energy hw _
  change off H < _
  linarith only [he,h1,h2,h3,h4,h5]

end StrongAdditivity.Bloch
