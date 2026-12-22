import StrongAdditivity.BlochTable
import StrongAdditivity.AuxiliarySlope

/-! # Curvature bound for the four cells and a moving auxiliary qubit -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

variable {p : Tab} {d : ℝ} {T : Q}

theorem supported_table (hp : pos p) (hd : 0 < d) (ht : Reg T)
    (hk : kappa (T + visible p d) = kappa T) (H : Q) :
    omega T H + support (kappa T) (gram p) H ≤ omega (T + visible p d) H := by
  have hr := visible_reg hp hd
  have hw := ht.add hr.2.le hr.1.le
  have ha := gram_allowance hp ht.kappa_pos
  have hb := bias_allowance hd (kappa T)
  have h0 : 0 ≤ support (kappa T) (bias d) H := by
    simp only [support,base,wedge,dot,bias,massQ,off,diff,zero_mul,sub_zero,
      add_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_div]
    positivity
  have h1 := omega_difference ht hr.2.le hw hk (add_allowance ha hb) H
  have h2 := support_add ha hb H
  unfold visible at *
  linarith only [h0,h1,h2]

/-- At equal off-diagonal logarithms, the entropy Hessian of the sum is
bounded by the auxiliary Hessian plus the Fisher and square-root terms. -/
theorem hessian_bound (hp : pos p) (hd : 0 < d) (ht : Reg T)
    (hk : kappa (T + visible p d) = kappa T) (U : Q) (v : Tab) :
    curvature (T + visible p d) (U + velocity p v) ≤
      curvature T U + fisher p v + kappa T * penalty p v := by
  let W := T + visible p d
  let V := U + velocity p v
  let H := response W V
  have hr := visible_reg hp hd
  have hw : Reg W := ht.add hr.2.le hr.1.le
  have h1 : pair V H = curvature W V := response_eval hw _
  have h2 : omega W H = curvature W V := response_energy hw _
  have h3 := response_bound ht U H
  have h4 := table_bound hp ht.kappa_pos v H
  have h5 := supported_table hp hd ht hk H
  change omega T H + _ ≤ omega W H at h5
  have he : pair V H = pair U H + pair (velocity p v) H := pair_add _ _ _
  change curvature W V ≤ _
  linarith only [h1,h2,h3,h4,h5,he]

end StrongAdditivity.Bloch
