import StrongAdditivity.GainScaling
import StrongAdditivity.GainCurvature
import StrongAdditivity.SupportGain

/-! # Homogeneity and concavity for arbitrary nonnegative six-tuples -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped ComplexOrder

theorem cone_normalize {p : Slot → ℝ} (hp : 0 ≤ p) (h : p ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∃ x ∈ lawDomain Slot, p = m • x := by
  have hpos : 0 < ∑ i, p i := by
    apply (Finset.sum_pos' (fun i _ => show 0 ≤ p i from hp i))
    have he : ∃ i, p i ≠ 0 := by
      by_contra! he
      exact h (funext he)
    obtain ⟨i, hi⟩ := he
    exact ⟨i,Finset.mem_univ _,lt_of_le_of_ne (hp i) (Ne.symm hi)⟩
  let m := ∑ i, p i
  refine ⟨m,hpos,m⁻¹ • p,⟨fun i => mul_nonneg (inv_nonneg.mpr hpos.le) (hp i),?_⟩,?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ hpos.ne'
  · rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]

theorem gain_superadditive {p q : Slot → ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    gainAt 0 p + gainAt 0 q ≤ gainAt 0 (p + q) :=
  Six.gain_add hp hq

theorem gain_concave_cone : ConcaveOn ℝ (Set.Ici (0 : Slot → ℝ)) (gainAt 0) :=
  Six.closed_concave

end StrongAdditivity
