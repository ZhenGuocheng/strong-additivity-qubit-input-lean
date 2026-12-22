import StrongAdditivity.LogGradient

/-! # Bounds for the off-diagonal logarithm at the ends of the feasible interval -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

variable {A : Q}

theorem kappa_eq (A : Q) :
    kappa A = off A / rad A * ((log (hi A)-log (lo A))/2) :=
  (grad_kappa A).symm

theorem Reg.kappa_cont (ha : Reg A) : ContinuousAt kappa A := by
  have hr : ContinuousAt rad A := by unfold rad off diff; fun_prop
  have hx : ContinuousAt off A := continuous_snd.fst.continuousAt
  have hm : ContinuousAt massQ A := continuous_fst.continuousAt
  have hu : ContinuousAt hi A := (hm.add hr).div_const _
  have hl : ContinuousAt lo A := (hm.sub hr).div_const _
  rw [show kappa = fun M => off M / rad M * ((log (hi M)-log (lo M))/2)
    from funext kappa_eq]
  exact (hx.div hr ha.rad_pos.ne').mul (((hu.log ha.upper.ne').sub
    (hl.log ha.pos.ne')).div_const _)

theorem Reg.kappa_upper (ha : Reg A) : kappa A ≤ off A / (2*lo A) := by
  have he := log_le_sub_one_of_pos (div_pos ha.upper ha.pos)
  have he' : hi A / lo A - 1 = rad A / lo A := by
    rw [← rad_gap,sub_div,div_self ha.pos.ne']
  rw [log_div ha.upper.ne' ha.pos.ne',he'] at he
  rw [kappa_eq]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 2))
    (div_nonneg ha.1.le ha.rad_pos.le)).trans_eq ?_
  have hr := ha.rad_pos
  have hl := ha.pos
  field_simp

theorem Reg.lower_iff (ha : Reg A) (b : ℝ) :
    b < kappa A ↔ lo A < exp (log (hi A) - b * (2*rad A) / off A) := by
  rw [← log_lt_iff_lt_exp ha.pos,kappa_eq]
  have hr := ha.rad_pos
  have ho := ha.1
  constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

end StrongAdditivity.Bloch
