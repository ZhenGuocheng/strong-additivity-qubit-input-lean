import StrongAdditivity.LogDifferential
import StrongAdditivity.RelativeOrder

/-! # Exact quadratic remainder for the resolvent of a relative perturbation -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X Y H D Q : CMatrix A} {c r t : ℝ}

theorem resolvent_expansion (hx : X.PosDef) (hy : Y.PosDef) (ht : t ∈ Icc (0:ℝ) 1) :
    logField X (Y-X) t - resDiff X Y t =
      logField X ((Y-X) * (t • logRes Y t) * (Y-X)) t := by
  have he : resDiff X Y t = logRes X t * (Y-X) * logRes Y t := by
    rcases ht.1.eq_or_lt with ha | ha
    · simp [← ha,resDiff,logRes,logBlend]
    have hh := logRes_gap hy hx ht
    rw [resDiff,← neg_sub Y X,Matrix.mul_neg,Matrix.neg_mul,smul_neg,
      ← neg_sub (logRes X t),logRes_gap hx hy ht,neg_inj] at hh
    exact (smul_right_injective _ ha.ne') hh
  unfold logField
  conv_lhs => rw [he,← Matrix.mul_sub,logRes_gap hx hy ht,resDiff]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

theorem RelativeOrder.half (h : RelativeOrder X D c) (hx : X.PosDef) (hc : c ≤ 1/2) :
    (1/2:ℝ) • X ≤ X+D := by
  have hh := smul_le_smul_of_nonneg_right (neg_le_neg hc) hx.posSemidef.nonneg
  refine (le_of_eq ?_).trans (add_le_add le_rfl (hh.trans h.lower))
  module

theorem RelativeOrder.second (h : RelativeOrder X (Y-X) c) (hx : X.PosDef) (hy : Y.PosDef)
    (hc : c ≤ 1/2) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ (Y-X) * (t • logRes Y t) * (Y-X) ∧
    (Y-X) * (t • logRes Y t) * (Y-X) ≤ (2*c^2) • X := by
  have hd := hy.isHermitian.sub hx.isHermitian
  have hm := h.half hx hc
  rw [add_sub_cancel] at hm
  have hi := (logRes_bound hy ht).trans
    (pd_inv_antitone (hx.smul (by norm_num : (0:ℝ) < 1/2)) hy hm)
  rw [pd_inv_smul hx (by norm_num : (0:ℝ) < 1/2),show ((1:ℝ)/2)⁻¹ = 2 by norm_num] at hi
  constructor
  · have hn := smul_nonneg ht.1 (logRes_pd hy ht).posSemidef.nonneg
    simpa only [hd.eq] using
      ((nonneg_iff_posSemidef.mp hn).conjTranspose_mul_mul_same (Y-X)).nonneg
  · have hh := conj_mono hi (Y-X)
    simp only [hd.eq,Matrix.mul_smul,Matrix.smul_mul] at hh
    rw [Matrix.mul_smul,Matrix.smul_mul]
    rw [mul_smul]
    exact hh.trans (smul_le_smul_of_nonneg_left (h.square hx) zero_le_two)

end StrongAdditivity.IntegralProbe
