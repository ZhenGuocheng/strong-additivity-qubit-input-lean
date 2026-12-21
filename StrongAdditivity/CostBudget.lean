import StrongAdditivity.BlockCostLine
import StrongAdditivity.PeakTail

/-! # A uniform bound on the quadratic cost of a block displacement -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {I D F : Type} [Fintype I] [Fintype D] [Fintype F]

def costSize (C : CMatrix I) : ℝ := ∑ i, ∑ j, ‖C i j‖

theorem costSize_nonneg (C : CMatrix I) : 0 ≤ costSize C :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem costPair_expand (C : CMatrix I) (X Y : I → Matrix D F ℂ) :
    costPair C X Y = ∑ i, ∑ j, ip (X i) (C i j • Y j) := by
  simp only [costPair,ip,hsInner,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.re_sum]

theorem HS_le_mass (Y : I → Matrix D F ℂ) (i : I) : HS (Y i) ≤ √(tupleMass Y) :=
  Real.le_sqrt_of_sq_le ((HS_sq _).trans_le (hsSq_le_mass Y i))

theorem costPair_bound (C : CMatrix I) (X Y : I → Matrix D F ℂ) :
    |costPair C X Y| ≤ costSize C * √(tupleMass X) * √(tupleMass Y) := by
  rw [costPair_expand,costSize,Finset.sum_mul,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  apply (ip_bound _ _).trans
  rw [HS_smul_complex]
  refine (mul_le_mul (HS_le_mass X i) (mul_le_mul_of_nonneg_left (HS_le_mass Y j) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (HS_nonneg _)) (Real.sqrt_nonneg _)).trans_eq ?_
  ring

theorem cost_change {C : CMatrix I} (hc : C.IsHermitian) (Y Z : I → Matrix D F ℂ) :
    |(blockCost C (Y+Z)).re - (blockCost C Y).re| ≤
      costSize C * (2 * √(tupleMass Y) + √(tupleMass Z)) * √(tupleMass Z) := by
  have h := blockCost_step hc Y Z 1
  rw [one_smul, mul_one,one_pow,one_mul] at h
  rw [h,add_assoc,add_sub_cancel_left]
  have ha := costPair_bound C Y Z
  have hb : |(blockCost C Z).re| ≤ costSize C * √(tupleMass Z) * √(tupleMass Z) :=
    costPair_bound C Z Z
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

end StrongAdditivity
