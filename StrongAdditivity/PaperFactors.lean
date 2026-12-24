import StrongAdditivity.RangeLog

/-! # The constants of the repeated-label estimates in Section S4 -/

noncomputable section
namespace StrongAdditivity.RelativeLog

variable {a b l c M : ℝ}

def base (I : Type) [Fintype I] (a b : ℝ) := b*a/(2*(Fintype.card I : ℝ)^3)
def lowerScale (I : Type) [Fintype I] (a b M l c : ℝ) :=
  base I a b * (M^2)⁻¹ * l^3 * Real.exp (-|c|)
def complexity (M l c : ℝ) := 1 + Real.log M + |Real.log l| + |c|
def logConstant (I : Type) [Fintype I] (a b : ℝ) :=
  |Real.log (upper I)| + |Real.log (base I a b)| + Real.log 2 + 5

theorem base_pos (I : Type) [Fintype I] [Nonempty I] (ha : 0 < a) (hb : 0 < b) :
    0 < base I a b := by unfold base; positivity

theorem constant_pos (I : Type) [Fintype I] (a b : ℝ) : 0 < logConstant I a b := by
  unfold logConstant
  have h := Real.log_pos one_lt_two
  positivity

theorem lower_eq (I : Type) [Fintype I] [Nonempty I] (ha : 0 < a)
    (hm : 1 ≤ M) (hl : 0 < l) (b c : ℝ) :
    (ratio I (a*l) (2/(M^2)⁻¹))⁻¹ * (b*l^2*Real.exp (-|c|)) = lowerScale I a b M l c := by
  have hn : (0:ℝ) < Fintype.card I := by positivity
  have hM := zero_lt_one.trans_le hm
  unfold ratio gramFactor lowerScale base
  field_simp

theorem gap_small (hb : b ≤ 1) (hl : 0 < l) (hl' : l ≤ 1) (c : ℝ) :
    b*l^2*Real.exp (-|c|) ≤ 1 := by
  have he : Real.exp (-|c|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  calc
    _ ≤ 1*l^2*Real.exp (-|c|) := by gcongr
    _ ≤ 1*1*1 := by gcongr; exact pow_le_one₀ hl.le hl'
    _ = _ := by norm_num

theorem factor_bound (I : Type) [Fintype I] [Nonempty I] (ha : 0 < a) (hb : 0 < b)
    (hm : 1 ≤ M) (hl : 0 < l) (c : ℝ) :
    rangeFactor I (a*l) (M^2)⁻¹ (b*l^2*Real.exp (-|c|)) ≤
      logConstant I a b * complexity M l c := by
  have hM := zero_lt_one.trans_le hm
  have h := base_pos I ha hb
  have ht : Real.log (1+M^2) ≤ Real.log 2 + 2*Real.log M := by
    have hh := Real.log_le_log (by positivity : 0 < 1+M^2) (by nlinarith : 1+M^2 ≤ 2*M^2)
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hh
    simpa only [Nat.cast_ofNat] using hh
  have hp := Real.log_nonneg hm
  have hs : 1 ≤ complexity M l c := by
    unfold complexity
    linarith [abs_nonneg (Real.log l),abs_nonneg c]
  have hk := le_mul_of_one_le_right (by have h₂ := Real.log_pos one_lt_two; positivity :
    0 ≤ |Real.log (upper I)| + |Real.log (base I a b)| + Real.log 2) hs
  rw [rangeFactor,lower_eq I ha hm hl b c,lowerScale,Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_mul (by positivity) (by positivity),
    Real.log_mul h.ne' (by positivity),Real.log_inv,Real.log_pow,Real.log_pow,inv_inv,
    logConstant,add_mul]
  unfold complexity at *
  norm_num only [Nat.cast_ofNat]
  linarith only [ht,hp,hk,abs_nonneg (Real.log l),abs_nonneg c,
    le_abs_self (Real.log (upper I)),neg_le_abs (Real.log (base I a b)),neg_le_abs (Real.log l)]

end StrongAdditivity.RelativeLog
