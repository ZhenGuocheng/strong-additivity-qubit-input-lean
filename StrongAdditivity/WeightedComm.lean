import StrongAdditivity.WeightedLink

/-! # A pointwise penalty bound uniform over half the integration interval -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {i k : I} {x t : ℝ} {Y N : I → CMatrix A}

theorem weighted_comm (h : i ≠ k) (hn : N k = N i) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hb : 1/2 ≤ t) (hx : 0 < x) (hg : x • rowG Y i ≤ rowG Y k) :
    HS (commMat (logLeft (Y i) - logLeft (Y k)) (N i) * Y i) ≤
      (2*√(x⁻¹)+1) * HS ((GainMap.pair h ht ht').residual Y (act N Y)) := by
  let L := mixed Y i k t
  let V : LinkMatrix A := (GainMap.pair h ht ht').residual Y (act N Y)
  have hi := HS_linkBlock false V
  have hk := HS_linkBlock true V
  dsimp only [V] at hi hk
  rw [extract_residual h hn, multiplier, ite_eq_right (by decide : ¬false = true),one_smul] at hi
  rw [extract_residual h hn,multiplier,ite_eq_left rfl,HS_smul,abs_of_nonneg (Real.sqrt_nonneg _)] at hk
  have h₀ : 1/2 ≤ √t := by
    apply Real.le_sqrt_of_sq_le
    linarith
  have h₁ : HS (commMat (L - logLeft (Y k)) (N i) * Y k) ≤ 2 * HS V := by
    have h₂ := mul_le_mul_of_nonneg_right h₀ (HS_nonneg (commMat (L - logLeft (Y k)) (N i) * Y k))
    have h₃ := h₂.trans hk
    linarith only [h₃]
  have he : commMat (logLeft (Y i) - logLeft (Y k)) (N i) =
      commMat (L - logLeft (Y k)) (N i) - commMat (L - logLeft (Y i)) (N i) := by
    simp only [commMat,Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [he,Matrix.sub_mul]
  apply (HS_sub _ _).trans
  apply (add_le_add ((gram_transfer hx hg _).trans
    (mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _))) hi).trans_eq
  change √(x⁻¹) * (2 * HS V) + HS V = (2 * √(x⁻¹) + 1) * HS V
  ring

theorem weighted_sq (h : i ≠ k) (hn : N k = N i) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hb : 1/2 ≤ t) (hx : 0 < x) (hg : x • rowG Y i ≤ rowG Y k) :
    hsSq (commMat (logLeft (Y i) - logLeft (Y k)) (N i) * Y i) ≤
      (2*√(x⁻¹)+1)^2 * hsSq ((GainMap.pair h ht ht').residual Y (act N Y)) := by
  simpa only [HS_sq,mul_pow] using pow_le_pow_left₀ (HS_nonneg _)
    (weighted_comm h hn ht ht' hb hx hg) 2

end StrongAdditivity.IntegralProbe
