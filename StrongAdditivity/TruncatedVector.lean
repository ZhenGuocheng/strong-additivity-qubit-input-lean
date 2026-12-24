import StrongAdditivity.TruncationGram
import QIT.States.Geometry.FuchsVdG

/-! # Normalized truncations and trace distance, including a zero retained vector -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {z : PureVector (A × B)} (s : SVDBasis (coeff z.amp))

theorem normalize_cut {v : A × B → ℂ} (hv : 0 < mass v)
    (he : star z.amp ⬝ᵥ v = (mass v : ℂ)) :
    ∃ y : PureVector (A × B), schmidtRank y.amp = schmidtRank v ∧
      z.overlapSq y = mass v := by
  let c : ℂ := ↑(Real.sqrt (mass v))⁻¹
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hv).ne')
  let y := PureVector.normalize v hv
  have hy : y.amp = c • v := rfl
  refine ⟨y,?_,?_⟩
  · rw [hy,schmidtRank,show coeff (c • v) = c • coeff v from rfl,
      Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr hc)]
    rfl
  have h : z.overlap y = (Real.sqrt (mass v) : ℂ) := by
    change star z.amp ⬝ᵥ y.amp = _
    rw [hy,dotProduct_smul,he,smul_eq_mul]
    unfold c
    rw [← Complex.ofReal_mul]
    congr 1
    have hs := inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hv).ne' (Real.sqrt (mass v))
    rwa [← sq,Real.sq_sqrt hv.le] at hs
  rw [PureVector.overlapSq,h,Complex.normSq_ofReal,← sq,Real.sq_sqrt hv.le]

/-- If the cutoff eliminates the entire vector, a product ket incurs
at most unit error, equal to the discarded weight in this case. -/
theorem truncate (T : ℝ) (d : ℕ) (hd : Real.exp T ≤ d) :
    ∃ y : PureVector (A × B), schmidtRank y.amp ≤ d ∧
      (y.state.normalizedTraceDistance z.state)^2 ≤ discarded s T := by
  suffices ∃ y : PureVector (A × B), schmidtRank y.amp ≤ d ∧
      1 - z.overlapSq y ≤ discarded s T by
    obtain ⟨y,hy,he⟩ := this
    refine ⟨y,hy,?_⟩
    rw [State.normalizedTraceDistance_comm]
    have h := (z.normalizedTraceDistance_le_sqrt_one_sub_overlapSq y).trans
      (Real.sqrt_le_sqrt he)
    exact (pow_le_pow_left₀ (State.normalizedTraceDistance_nonneg _ _) h 2).trans_eq
      (Real.sq_sqrt (discarded_nonneg s T))
  rcases (mass_nonneg (unscaled s T)).eq_or_lt with h | h
  · let a := basisKet (Classical.choice z.state.marginalA.nonempty)
    let b := basisKet (Classical.choice z.state.marginalB.nonempty)
    have hd' : 0 < d := by exact_mod_cast (Real.exp_pos T).trans_le hd
    refine ⟨a.prod b,(Matrix.rank_vecMulVec_le a.amp b.amp).trans hd',?_⟩
    rw [cropped_mass] at h
    unfold PureVector.overlapSq
    linarith [Complex.normSq_nonneg (z.overlap (a.prod b))]
  have he := (cropped_inner s T).1
  rw [← cropped_mass] at he
  obtain ⟨y,hy,ho⟩ := normalize_cut h he
  refine ⟨y,hy.trans_le (cropped_rank s T d hd),?_⟩
  rw [ho,cropped_mass]
  linarith

end Preparation

end StrongAdditivity
