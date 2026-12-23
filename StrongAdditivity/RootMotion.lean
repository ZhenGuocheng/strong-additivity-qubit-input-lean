import StrongAdditivity.ColumnMotion

/-! # Two derivatives of the moving off-diagonal entry -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {p q : ℝ → ℝ} {a b t : ℝ}

theorem deriv_crossV (ha : HasDerivAt p a t) (hb : HasDerivAt q b t)
    (hp : 0 < p t) (hq : 0 < q t) :
    HasDerivAt (fun s => -(√(p s) * √(q s))) (crossV (√(p t)) (√(q t)) a b) t :=
  ((ha.sqrt hp.ne').mul (hb.sqrt hq.ne')).neg

theorem deriv_root_rate (ha : HasDerivAt p a t) (hp : 0 < p t) :
    HasDerivAt (fun s => a / (2 * √(p s))) (-(a^2 / (4 * √(p t)^3))) t := by
  have hx := Real.sqrt_pos.mpr hp
  have hh := (hasDerivAt_const t a).div ((ha.sqrt hp.ne').const_mul 2) (by positivity)
  convert! hh using 1
  field_simp
  ring

theorem deriv_crossE (ha : HasDerivAt p a t) (hb : HasDerivAt q b t)
    (hp : 0 < p t) (hq : 0 < q t) :
    HasDerivAt (fun s => crossV (√(p s)) (√(q s)) a b)
      (crossE (√(p t)) (√(q t)) a b) t := by
  have hx := Real.sqrt_pos.mpr hp
  have hy := Real.sqrt_pos.mpr hq
  have h₁ := (deriv_root_rate ha hp).mul (hb.sqrt hq.ne')
  have h₂ := (ha.sqrt hp.ne').mul (deriv_root_rate hb hq)
  rw [crossE_eq hx hy]
  convert! (h₁.add h₂).neg using 1
  field_simp
  ring

theorem deriv_square_root (ha : HasDerivAt p a t) (hp : 0 < p t) :
    HasDerivAt (fun s => √(p s) ^ 2) a t := by
  have hx := Real.sqrt_pos.mpr hp
  convert! (ha.sqrt hp.ne').pow 2 using 1
  norm_num
  field_simp

end Six

end StrongAdditivity
