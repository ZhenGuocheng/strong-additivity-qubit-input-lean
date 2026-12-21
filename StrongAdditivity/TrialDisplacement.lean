import StrongAdditivity.TrialFlux
import StrongAdditivity.TrialWindow

/-! # Replacing the direction of the off-diagonal block -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {I D F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F]

omit [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F] in
theorem trial_sub (Y Z T : I → Matrix D F ℂ) (b h : ℝ) :
    trialTuple Y Z b h - trialTuple Y T b h = trialTuple 0 (Z-T) b h := by
  funext i
  ext x y
  cases x <;> cases y <;> simp [trialTuple,twoCopy,smul_sub]

omit [DecidableEq I] [DecidableEq D] [DecidableEq F] in
theorem trial_distance (Y Z T : I → Matrix D F ℂ) (b h : ℝ) :
    tupleMass (trialTuple Y Z b h - trialTuple Y T b h) = h^2 * tupleMass (Z-T) := by
  rw [trial_sub,tupleMass_trial,tupleMass_zero_blocks,mul_zero,zero_add]

namespace GainMap
variable (S : GainMap I) (Y Z T : I → Matrix D F ℂ)

theorem flux_change [Nonempty I] [Nonempty D] (t : ℝ) {h : ℝ} (hh : 0 < h) :
    |S.flux Y Z h t - S.flux Y T h t| ≤
      4 * S.factor * √((1+Real.exp t)*tupleMass Y + h^2 * tupleMass T +
        h^2 * tupleMass (Z-T) + 1) * √(tupleMass (Z-T)) / h := by
  let U := trialTuple Y T (copyScale t) h
  let V := trialTuple Y Z (copyScale t) h
  have he : U + (V-U) = V := by abel
  have hb := blockGain_bound S.orthogonal S.bounded U (V-U)
  rw [he,show tupleMass (V-U) = _ from trial_distance Y Z T (copyScale t) h,
    show tupleMass U = _ from tupleMass_trial Y T (copyScale t) h,copyScale_sq,
    Real.sqrt_mul (sq_nonneg h),Real.sqrt_sq hh.le] at hb
  rw [flux,flux,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (pow_pos hh _),
    div_le_div_iff₀ (pow_pos hh 2) hh]
  exact (mul_le_mul_of_nonneg_right hb hh.le).trans_eq (by unfold factor; ring)

end GainMap
end StrongAdditivity
