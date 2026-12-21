import StrongAdditivity.MaskNorm
import StrongAdditivity.CommutatorTrace

/-! # The algebra preserved by a spectral pinching -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A : Type} [Fintype A] [DecidableEq A] (a : A → ℤ) (X Y : CMatrix A)

omit [Fintype A] [DecidableEq A] in
theorem binMask_sub : binMask a a (X-Y) = binMask a a X - binMask a a Y := by
  ext i j
  by_cases h : a i = a j <;> simp [binMask,h]

omit [Fintype A] [DecidableEq A] in
theorem binMask_adj : binMask a a Xᴴ = (binMask a a X)ᴴ := by
  ext i j
  by_cases h : a i = a j
  · simp [binMask,h]
  · simp [binMask,h,Ne.symm h]

omit [DecidableEq A] in
theorem binMask_hs : HS (binMask a a X) ≤ HS X := by
  rw [HS_sqrt,HS_sqrt,hsSq_sum,hsSq_sum]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases h : a i = a j
  · simp [binMask,h]
  · simpa only [binMask,Matrix.of_apply,ite_eq_right h,map_zero] using Complex.normSq_nonneg (X i j)

omit [DecidableEq A] in
theorem binMask_right :
    binMask a a (X * binMask a a Y) = binMask a a X * binMask a a Y := by
  ext i j
  simp only [binMask,Matrix.of_apply,Matrix.mul_apply]
  by_cases h : a i = a j
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : a k = a j
    · rw [ite_eq_left (h.trans hk.symm)]
    · rw [ite_eq_right hk,mul_zero,mul_zero]
  · rw [ite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : a k = a j
    · rw [ite_eq_right (fun hi => h (hi.trans hk)),zero_mul]
    · rw [ite_eq_right hk,mul_zero]

omit [DecidableEq A] in
theorem binMask_left :
    binMask a a (binMask a a X * Y) = binMask a a X * binMask a a Y := by
  apply Matrix.conjTranspose_injective
  simp only [← binMask_adj,Matrix.conjTranspose_mul,binMask_right]

variable {X Y}

omit [DecidableEq A] in
theorem binMask_comm (h : binMask a a X = X) (he : X*Y = Y*X) :
    X * binMask a a Y = binMask a a Y * X := by
  have hl := binMask_left a X Y
  have hr := binMask_right a Y X
  rw [h,he] at hl
  rw [h] at hr
  exact hl.symm.trans hr

theorem binMask_diag (d : ℤ → ℝ) (M : CMatrix A) :
    realDiag (fun i => d (a i)) * binMask a a M =
      binMask a a M * realDiag (fun i => d (a i)) := by
  ext i j
  by_cases h : a i = a j <;> simp [binMask,realDiag,h,mul_comm]

theorem binMask_fixed {d : A → ℝ} (b : ℝ → ℤ) (h : realDiag d * X = X * realDiag d) :
    binMask (fun i => b (d i)) (fun i => b (d i)) X = X := by
  ext i j
  simp only [binMask,Matrix.of_apply]
  split
  · rfl
  next he =>
    have hg : commMat (realDiag d) X = 0 := sub_eq_zero.mpr h
    have hi := commMat_diag d X i j
    rw [hg,Matrix.zero_apply] at hi
    have hh : ((d i - d j : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr (fun e => he (congrArg b e))
    exact ((mul_eq_zero.mp hi.symm).resolve_left hh).symm

end StrongAdditivity
