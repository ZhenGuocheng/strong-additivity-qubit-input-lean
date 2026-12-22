import StrongAdditivity.LogRemainder

/-! # Uniform expansion for a quadratic path of positive matrices -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X Y H D Q : CMatrix A} {c r t : ℝ}

omit [DecidableEq A] in
theorem RelativeOrder.weaken (h : RelativeOrder X D c) (hx : 0 ≤ X) (hr : c ≤ r) :
    RelativeOrder X D r := by
  exact ⟨h.pos.trans hr,(smul_le_smul_of_nonneg_right (neg_le_neg hr) hx).trans h.lower,
    h.upper.trans (smul_le_smul_of_nonneg_right hr hx)⟩

theorem taylor_quadratic (hx : X.PosDef) (hy : Y.PosDef)
    (hd : RelativeOrder X D c) (hq : RelativeOrder X Q c) (hc : 1 ≤ c)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 4*c*r ≤ 1) (he : Y = X + r • D + r^2 • Q) :
    ‖cfc Real.log Y - cfc Real.log X - r • logDifferential X D‖ ≤ 9*c^2*r^2 := by
  have h : Y-X = r • D + r^2 • Q := by rw [he]; abel
  have hh : RelativeOrder X (Y-X) (2*c*r) := by
    rw [h]
    apply ((hd.scale hr).add (hq.scale (sq_nonneg r))).weaken hx.posSemidef.nonneg
    nlinarith only [mul_le_mul_of_nonneg_right
      (show r^2 ≤ r by nlinarith) hd.pos]
  have hl := log_remainder hx hy hh (by linarith)
  rw [h,differential_add hx,differential_smul,differential_smul,← sub_sub] at hl
  have hm := differential_norm hx hq
  apply le_trans (norm_le_norm_sub_add _ (r^2 • logDifferential X Q))
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine (add_le_add hl (mul_le_mul_of_nonneg_left hm (sq_nonneg _))).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right (show c ≤ c^2 by nlinarith) (sq_nonneg r)]

end StrongAdditivity.IntegralProbe
