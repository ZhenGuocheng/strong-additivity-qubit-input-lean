import StrongAdditivity.BlockTaylor

/-! # Uniform value and derivative bounds on orthogonal block maps -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    [Nonempty I] [Nonempty D] {K : I → Matrix B E ℂ} {q : I → ℝ}

omit [DecidableEq I] [DecidableEq D] [DecidableEq F] [Nonempty I] [Nonempty D] in
@[simp] theorem tupleMass_zero_blocks : tupleMass (0 : I → Matrix D F ℂ) = 0 := by
  simp [tupleMass_eq]

omit [DecidableEq I] [DecidableEq E] [DecidableEq F] [Nonempty I] [Nonempty D] in
@[simp] theorem defect_zero (K : I → Matrix B E ℂ) :
    defect K (0 : I → Matrix D F ℂ) = 0 := by
  simp [defect,gamma,combine_tensor]

omit [DecidableEq E] [DecidableEq F] in
theorem defect_bound (hk : OrthogonalMap K q) (hq : ∀ i, q i ≤ 1) (Y : I → Matrix D F ℂ) :
    HS (defect K Y) ≤ holderFactor I B * √(tupleMass Y + 1) := by
  simpa only [stepBlocks,one_smul,zero_add,tupleMass_zero_blocks,defect_zero,sub_zero,
    Real.sqrt_one,mul_one] using
    defect_holder hk hq 0 Y zero_lt_one le_rfl

omit [DecidableEq E] [DecidableEq F] in
theorem gainVelocity_bound (hk : OrthogonalMap K q) (hq : ∀ i, q i ≤ 1)
    (Y Z : I → Matrix D F ℂ) :
    |gainVelocity K Y Z| ≤ 2 * (holderFactor I B * √(tupleMass Y+1) * √(tupleMass Z)) := by
  have h := defect_bound hk hq Y
  rw [gainVelocity, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left ((ip_bound _ _).trans
    (mul_le_mul h (hk.HS_le hq Z) (HS_nonneg _) ((HS_nonneg _).trans h))) (by norm_num)

theorem blockGain_bound (hk : OrthogonalMap K q) (hq : ∀ i, q i ≤ 1)
    (Y Z : I → Matrix D F ℂ) :
    |blockGain K q (Y+Z) - blockGain K q Y| ≤
      4 * holderFactor I B * √(tupleMass Y + tupleMass Z + 1) * √(tupleMass Z) := by
  have ha := blockGain_taylor hk hq Y Z zero_le_one le_rfl
  rw [stepBlocks,one_smul,one_mul,Real.sqrt_one,mul_one,one_mul] at ha
  have hb := gainVelocity_bound hk hq Y Z
  have hc := Real.sqrt_le_sqrt (show tupleMass Y+1 ≤ tupleMass Y+tupleMass Z+1 by
    linarith [tupleMass_nonneg Z])
  have hd := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (holderFactor_nonneg I B)) (Real.sqrt_nonneg (tupleMass Z))
  exact abs_le.mpr ⟨by linarith [(abs_le.mp ha).1,(abs_le.mp hb).1],
    by linarith [(abs_le.mp ha).2,(abs_le.mp hb).2]⟩

end StrongAdditivity
