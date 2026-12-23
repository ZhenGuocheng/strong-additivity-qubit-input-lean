import StrongAdditivity.KernelProjection

/-! # Rank and kernel of a positive rank-one increment -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]
  {X Y P Q T V W : CMatrix A} {a b s r δ μ : ℝ}

omit [DecidableEq A] in
theorem rank_update_le (X T : CMatrix A) (s : ℝ) :
    (X+s • T).rank ≤ X.rank + T.rank := by
  have hin : (X+s • T).mulVecLin.range ≤ X.mulVecLin.range ⊔ T.mulVecLin.range := by
    rintro _ ⟨v,rfl⟩
    rw [Matrix.mulVecLin_apply,Matrix.add_mulVec,Matrix.smul_mulVec]
    refine Submodule.add_mem_sup ⟨v,rfl⟩ ?_
    exact (T.mulVecLin.range.restrictScalars ℝ).smul_mem s ⟨v,rfl⟩
  exact (Submodule.finrank_mono hin).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [DecidableEq A] in
theorem ker_update (hx : 0 ≤ X) (ht : 0 ≤ T) (hs : 0 < s) :
    (X+s • T).mulVecLin.ker = X.mulVecLin.ker ⊓ T.mulVecLin.ker := by
  ext v
  change (X+s • T) *ᵥ v = 0 ↔ X *ᵥ v = 0 ∧ T *ᵥ v = 0
  rw [Matrix.add_mulVec,Matrix.smul_mulVec]
  constructor
  · intro he
    have hz := congrArg (fun w => star v ⬝ᵥ w) he
    rw [dotProduct_add,dotProduct_smul,dotProduct_zero] at hz
    have hp := nonneg_iff_posSemidef.mp hx
    have hq := nonneg_iff_posSemidef.mp ht
    have h0 := hp.dotProduct_mulVec_nonneg v
    have h1 : 0 ≤ s • (star v ⬝ᵥ T *ᵥ v) := smul_nonneg hs.le (hq.dotProduct_mulVec_nonneg v)
    have hv := (add_eq_zero_iff_of_nonneg h0 h1).mp hz
    exact ⟨hp.dotProduct_mulVec_zero_iff.mp hv.1,
      hq.dotProduct_mulVec_zero_iff.mp ((smul_eq_zero.mp hv.2).resolve_left hs.ne')⟩
  · rintro ⟨ha,hb⟩
    rw [ha,hb,smul_zero,zero_add]

omit [DecidableEq A] in
theorem rank_nullity (X : CMatrix A) :
    X.rank + Module.finrank ℂ X.mulVecLin.ker = Fintype.card A := by
  have h := X.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  exact h

theorem strict_update (hx : 0 ≤ X) (ht : 0 ≤ T) (hs : 0 < s)
    (hh : trPair T (kerPart X) ≠ 0) : X.rank < (X+s • T).rank := by
  by_contra! hr
  have he : (X+s • T).mulVecLin.ker = X.mulVecLin.ker := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [ker_update hx ht hs]
      exact inf_le_left
    have h₁ := rank_nullity X
    have h₂ := rank_nullity (X+s • T)
    omega
  rw [ker_update hx ht hs] at he
  have hle : X.mulVecLin.ker ≤ T.mulVecLin.ker := inf_eq_left.mp he
  have hz : T * kerPart X = 0 := by
    apply Matrix.mulVec_injective
    funext v
    rw [Matrix.zero_mulVec,← Matrix.mulVec_mulVec]
    apply hle
    change X *ᵥ kerPart X *ᵥ v = 0
    rw [Matrix.mulVec_mulVec,mul_ker (nonneg_iff_posSemidef.mp hx).isHermitian,Matrix.zero_mulVec]
  exact hh (by simp [trPair,hz])

end StrongAdditivity.IntegralProbe
