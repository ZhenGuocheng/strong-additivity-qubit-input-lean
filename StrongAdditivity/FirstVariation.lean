import StrongAdditivity.WeightedGains
import StrongAdditivity.ShiftBound
import StrongAdditivity.ScoreSupremum

/-! # A finite difference bound for the first variation at an approximate optimum -/

noncomputable section
namespace StrongAdditivity.Regulation
open Matrix QIT

variable {I B E A : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] (u : Regulation I)
    {K : I → Matrix B E ℂ} (hk : OrthogonalMap K (fun _ => 1)) {C : CMatrix I}

def first (C : CMatrix I) (N : ℕ) (Y Z : I → CMatrix A) :=
  u.sumGain hk N (fun S => S.vel Y Z) - 2 * costPair (u.shifted C (u.optimum K C) N) Y Z

def gainError (B : Type) [Fintype B] (Y Z : I → CMatrix A) :=
  2 * variationFactor I B * √(tupleMass Y + tupleMass Z + 1) * √(tupleMass Z)

theorem first_scale (C : CMatrix I) (N : ℕ) (Y Z : I → CMatrix A) (t : ℝ) :
    u.first hk C N Y (t • Z) = t * u.first hk C N Y Z := by
  have he (S : GainMap I) : S.vel Y (t • Z) = t * S.vel Y Z := by
    rw [GainMap.vel,gainVelocity,combine_smul,ip_smul,GainMap.vel,gainVelocity]
    ring
  simp only [first,he,sumGain_mul,costPair_smul]
  ring

omit [DecidableEq I] [DecidableEq A] [DecidableEq B] in
theorem gainError_nonneg (B : Type) [Fintype B] (Y Z : I → CMatrix A) :
    0 ≤ gainError B Y Z := by
  have h := variationFactor_nonneg I B
  unfold gainError
  positivity

variable [Nonempty I] [Nonempty A]

theorem total_remainder (N : ℕ) (Y Z : I → CMatrix A) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |u.sumGain hk N (fun S => S.value (stepBlocks Y Z t)) -
      u.sumGain hk N (fun S => S.value Y) - t * u.sumGain hk N (fun S => S.vel Y Z)| ≤
      u.weightBound * (u.q^N)⁻¹ * (t * √t * gainError B Y Z) := by
  rw [← sumGain_sub,← sumGain_mul,← sumGain_sub]
  apply (u.sumGain_abs hk N _).trans
  apply u.sumGain_bound hk N _ (mul_nonneg (by positivity) (gainError_nonneg B Y Z))
  intro s _
  apply ((u.component hk s).taylor Y Z ht ht').trans
  unfold gainError
  have h := u.component_factor hk s
  convert mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ t * √t * 2 * √(tupleMass Y + tupleMass Z + 1) * √(tupleMass Z)) using 1 <;> ring

theorem first_upper (hc : C.IsHermitian) (N : ℕ) (Y Z : I → CMatrix A)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * u.first hk C N Y Z ≤ u.optimum K C * tupleMass Y - u.score K C N Y +
      u.weightBound * (u.q^N)⁻¹ * (t * √t * gainError B Y Z) +
      t^2 * ((costSize C + |u.optimum K C|) * tupleMass Z) := by
  let c := u.optimum K C
  have h₁ := (abs_le.mp (u.total_remainder hk N Y Z ht ht')).1
  have h₂ := mul_le_mul_of_nonneg_left (u.shifted_le C c N Z) (sq_nonneg t)
  have h₃ := sub_nonpos.mpr (u.score_le hk hc N (stepBlocks Y Z t))
  rw [u.split_score hk] at h₃
  have h₄ := u.split_score hk C c N Y
  have h₅ := blockCost_step (u.shifted_hermitian hc c N) Y Z t
  change (blockCost _ (stepBlocks Y Z t)).re = _ at h₅
  rw [first]
  unfold c at *
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem first_abs (hc : C.IsHermitian) (N : ℕ) (Y Z : I → CMatrix A)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * |u.first hk C N Y Z| ≤ u.optimum K C * tupleMass Y - u.score K C N Y +
      u.weightBound * (u.q^N)⁻¹ * (t * √t * gainError B Y Z) +
      t^2 * ((costSize C + |u.optimum K C|) * tupleMass Z) := by
  have h := u.first_upper hk hc N Y ((-1 : ℝ) • Z) ht ht'
  have he : tupleMass ((-1 : ℝ) • Z) = tupleMass Z := by rw [tupleMass_scale]; norm_num
  rw [first_scale,neg_one_mul,gainError,he,mul_neg] at h
  rw [← show |t| * |u.first hk C N Y Z| = t * |u.first hk C N Y Z| by rw [abs_of_nonneg ht],← abs_mul,abs_le]
  exact ⟨neg_le.mp h,u.first_upper hk hc N Y Z ht ht'⟩

end StrongAdditivity.Regulation
