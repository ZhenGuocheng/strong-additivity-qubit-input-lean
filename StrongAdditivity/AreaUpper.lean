import StrongAdditivity.TrialFlux
import StrongAdditivity.FirstVariation
import StrongAdditivity.TrialWindow

/-! # A maximum principle for the integrated two-copy variation -/

noncomputable section
namespace StrongAdditivity.Regulation
open QIT Matrix MeasureTheory

variable {I B E A : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] (u : Regulation I)
    {K : I → Matrix B E ℂ} (hk : OrthogonalMap K (fun _ => 1)) {C : CMatrix I}

theorem sumGain_div (N : ℕ) (f : GainMap I → ℝ) (c : ℝ) :
    u.sumGain hk N (fun S => f S / c) = u.sumGain hk N f / c := by
  simp only [sumGain,Finset.sum_div,mul_div_assoc]

theorem total_flux (hc : C.IsHermitian) (N : ℕ) (Y Z : I → CMatrix A) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    u.sumGain hk N (fun S => S.flux Y Z h t) - (blockCost (u.shifted C (u.optimum K C) N) Z).re ≤
      (1+Real.exp t) * (u.optimum K C * tupleMass Y - u.score K C N Y) / h^2 := by
  let c := u.optimum K C
  let W := trialTuple Y Z (copyScale t) h
  have ha := sub_nonpos.mpr (u.score_le hk hc N W)
  rw [u.split_score hk] at ha
  unfold W at ha
  rw [cost_trial,copyScale_sq] at ha
  have hb := congrArg (fun x : ℝ => (1+Real.exp t) * x) (u.split_score hk C c N Y)
  unfold c at hb
  simp only [GainMap.flux,sumGain_div,sumGain_sub,sumGain_mul]
  rw [div_sub' (pow_pos hh 2).ne',div_le_div_iff_of_pos_right (pow_pos hh 2)]
  linarith only [ha,hb]

theorem flux_continuous (N : ℕ) (Y Z : I → CMatrix A) (h : ℝ) :
    Continuous (fun t => u.sumGain hk N (fun S => S.flux Y Z h t)) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (GainMap.continuous_flux _ _ _ _)

theorem total_area (N : ℕ) (Y Z : I → CMatrix A) (h R : ℝ) :
    (∫ t in (-R)..R, u.sumGain hk N (fun S => S.flux Y Z h t)) =
      u.sumGain hk N (fun S => S.area Y Z h R) := by
  unfold sumGain GainMap.area
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul]
  exact fun _ _ => (continuous_const.mul (GainMap.continuous_flux _ _ _ _)).intervalIntegrable _ _

theorem area_upper (hc : C.IsHermitian) (N : ℕ) (Y Z : I → CMatrix A)
    {r a : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (ha : 0 ≤ a)
    (hg : u.optimum K C * tupleMass Y - u.score K C N Y ≤ a * r^63) :
    u.sumGain hk N (fun S => S.area Y Z (r^24) (window r)) ≤
      2*window r * ((blockCost (u.shifted C (u.optimum K C) N) Z).re + 2*a*r^9) := by
  rw [← u.total_area hk]
  let b := (blockCost (u.shifted C (u.optimum K C) N) Z).re + 2*a*r^9
  have hw := window_nonneg hr hr'
  have he : (∫ _ : ℝ in (-window r)..(window r), b) = 2*window r * b := by
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_neg_eq_add,two_mul]
  rw [← he]
  apply intervalIntegral.integral_mono_on (by linarith) ((u.flux_continuous hk _ _ _ _).intervalIntegrable _ _)
    intervalIntegrable_const
  intro t ht
  exact sub_le_iff_le_add'.mp ((u.total_flux hk hc N Y Z (pow_pos hr 24) t).trans
    (score_budget hr hr' (abs_le.mpr ht) ha hg))

end StrongAdditivity.Regulation
