import StrongAdditivity.TruncatedGap
import StrongAdditivity.CommutatorTrace

/-! # Estimating the truncated log gap by the mean commutator energy -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Frequency MeasureTheory Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A] {X Y : CMatrix A} {U : BasisU A}
    {d : A → ℝ} {t b : ℝ}

def logEnergy (U : BasisU A) (d : A → ℝ) (X : CMatrix A) :=
  ∑ i, ∑ j, min 1 ((d i - d j)^2) * Complex.normSq (inFrame U X i j)

theorem logEnergy_nonneg (U : BasisU A) (d : A → ℝ) (X : CMatrix A) :
    0 ≤ logEnergy U d X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (le_min zero_le_one (sq_nonneg _)) (Complex.normSq_nonneg _)

def flowEnergy (U : BasisU A) (d : A → ℝ) (X : CMatrix A) (t : ℝ) :=
  ∑ i, ∑ j, oscillation (d i - d j) t * Complex.normSq (inFrame U X i j)

theorem wave_mass (x y t : ℝ) : Complex.normSq (wave t x - wave t y) = oscillation (x-y) t := by
  have he : wave t x - wave t y = (wave t (x-y) - 1) * wave t y := by
    rw [sub_mul,one_mul,wave,wave,wave,← Complex.exp_add,← mul_add,← Complex.ofReal_add,
      ← mul_add,sub_add_cancel]
  rw [he,Complex.normSq_eq_norm_sq,norm_mul,norm_wave,mul_one,oscillation]

theorem flowEnergy_eq (h : inFrame U Y = diagonal (fun i => wave t (d i))) (X : CMatrix A) :
    flowEnergy U d X t = HS (Y*X-X*Y)^2 := by
  rw [← ip_self,← frame_ip U,ip_self,HS_sq,hsSq_sum,inFrame_sub,inFrame_mul,inFrame_mul,h]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
    mul_comm (inFrame U X i j),← sub_mul,Complex.normSq_mul,wave_mass]

theorem flowEnergy_cont (U : BasisU A) (d : A → ℝ) (X : CMatrix A) :
    Continuous (flowEnergy U d X) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    (oscillation_cont _).mul continuous_const

theorem integrated_gap (U : BasisU A) (d : A → ℝ) (X : CMatrix A) :
    logEnergy U d X ≤ 6 * ∫ t in (-1:ℝ)..1, flowEnergy U d X t := by
  unfold flowEnergy
  rw [intervalIntegral.integral_finsetSum,Finset.mul_sum]
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum,Finset.mul_sum]
    · refine Finset.sum_le_sum fun j _ => ?_
      rw [intervalIntegral.integral_mul_const,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (truncated_gap _) (Complex.normSq_nonneg _)
    exact fun j _ => ((oscillation_cont _).mul continuous_const).intervalIntegrable _ _
  exact fun i _ => (continuous_finsetSum _ fun j _ =>
    (oscillation_cont _).mul continuous_const).intervalIntegrable _ _

theorem logEnergy_bound (h : ∀ t ∈ Icc (-1:ℝ) 1, flowEnergy U d X t ≤ b) :
    logEnergy U d X ≤ 12*b := by
  have he := intervalIntegral.integral_mono_on (μ := volume)
    (show (-1:ℝ) ≤ 1 by norm_num)
    ((flowEnergy_cont U d X).intervalIntegrable _ _) intervalIntegrable_const h
  rw [intervalIntegral.integral_const,smul_eq_mul] at he
  linarith only [integrated_gap U d X,he]

end StrongAdditivity
