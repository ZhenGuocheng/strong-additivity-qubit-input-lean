import StrongAdditivity.HolderDefect
import StrongAdditivity.TaylorBounds

/-! # A first-order remainder independent of the sizes of the input blocks -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

theorem holderFactor_nonneg (I B : Type) [Fintype I] [Fintype B] : 0 ≤ holderFactor I B := by
  unfold holderFactor
  positivity

def gainVelocity (K : I → Matrix B E ℂ) (Y Z : I → Matrix D F ℂ) :=
  2 * ip (defect K Y) (combine K Z)

theorem blockGain_taylor [Nonempty D] [Nonempty I] {K : I → Matrix B E ℂ} {q : I → ℝ}
    (hk : OrthogonalMap K q) (hq : ∀ i, q i ≤ 1) (Y Z : I → Matrix D F ℂ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |blockGain K q (stepBlocks Y Z t) - blockGain K q Y - t * gainVelocity K Y Z| ≤
      t * (2 * (holderFactor I B * √(tupleMass Y + tupleMass Z + 1) * √t * √(tupleMass Z))) := by
  let f := fun s => blockGain K q (stepBlocks Y Z s)
  have h0 : blockGain K q Y = f 0 := by simp [f, stepBlocks]
  rw [h0]
  apply increment_bound (f := f) ht
  intro s hs
  refine ⟨_, deriv_blockGain hk Y Z s, ?_⟩
  have h : HS (defect K (stepBlocks Y Z s) - defect K Y) ≤
      holderFactor I B * √(tupleMass Y + tupleMass Z + 1) * √t := by
    rcases hs.1.eq_or_lt with he | he
    · rw [← he, stepBlocks, zero_smul, add_zero, sub_self, HS_zero]
      exact mul_nonneg (mul_nonneg (holderFactor_nonneg _ _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    · exact (defect_holder hk hq Y Z he (hs.2.trans ht')).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2)
          (mul_nonneg (holderFactor_nonneg _ _) (Real.sqrt_nonneg _)))
  rw [gainVelocity, ← mul_sub, ip_comm _ (combine K Z), ip_comm (defect K Y) (combine K Z),
    ← ip_sub, ip_comm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left ((ip_bound _ _).trans
    (mul_le_mul h (hk.HS_le hq Z) (HS_nonneg _) ((HS_nonneg _).trans h))) (by norm_num)

end StrongAdditivity
