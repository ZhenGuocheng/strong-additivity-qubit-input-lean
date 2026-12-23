import StrongAdditivity.UpperReduction
import StrongAdditivity.Parallel

/-! # Restricting simultaneously to the two local supports -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B C E D F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

theorem coeff_range_right (z : PureVector (B × E)) :
    supp z.state.marginalB = (coeff z.amp)ᵀ.mulVecLin.range := by
  apply Submodule.eq_of_le_of_finrank_le
  · unfold supp
    rw [pure_right,Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · change (coeff z.amp)ᵀ.rank ≤ z.state.marginalB.matrix.rank
    rw [Matrix.rank_transpose,rank_right]
    exact le_rfl

theorem local_factor (U : ReferenceIsometry A B) (V : ReferenceIsometry C E)
    (x : PureVector (B × E)) (hu : supp x.state.marginalA ≤ U.matrix.mulVecLin.range)
    (hv : supp x.state.marginalB ≤ V.matrix.mulVecLin.range) :
    x.amp ∈ imageSpace (U.prod V) ⊤ := by
  rw [coeff_range] at hu
  rw [coeff_range_right] at hv
  obtain ⟨W,hw⟩ := factor_of_range _ _ hu
  have h : Wᵀ.mulVecLin.range ≤ V.matrix.mulVecLin.range := by
    have hh : W = U.matrixᴴ * coeff x.amp := by
      rw [← hw, ← Matrix.mul_assoc, U.isometry,Matrix.one_mul]
    rw [hh,Matrix.transpose_mul,Matrix.mulVecLin_mul]
    exact (LinearMap.range_comp_le_range _ _).trans hv
  obtain ⟨T,ht⟩ := factor_of_range _ _ h
  apply imageSpace_of_factor _ _ Tᵀ
  rw [Matrix.mul_assoc,← Matrix.transpose_mul,ht,Matrix.transpose_transpose,hw]

set_option maxHeartbeats 650000 in
theorem local_support (U : ReferenceIsometry A B) (V : ReferenceIsometry C E)
    (ρ : State (B × E)) (hu : supp ρ.marginalA ≤ U.matrix.mulVecLin.range)
    (hv : supp ρ.marginalB ≤ V.matrix.mulVecLin.range) :
    supp ρ ≤ imageSpace (U.prod V) ⊤ := by
  obtain ⟨I,inst,w,x,_,hx,_⟩ := EF_attained ρ
  rw [← hx] at hu hv ⊢
  rw [Law.mix_marginalA] at hu
  rw [Law.mix_marginalB] at hv
  apply Law.supp_mix_le
  intro i hi
  have hl := w.supp_le_mix (fun j => (x j).state.marginalA) hi
  have hr := w.supp_le_mix (fun j => (x j).state.marginalB) hi
  exact supp_pure_le (x := x i) (local_factor U V (x i) (hl.trans hu) (hr.trans hv))

theorem upper_local (U : ReferenceIsometry A B) (V : ReferenceIsometry C E)
    (ρ : State (A × C)) {r : ℕ} (h : UpperRankLE (supp (liftState (U.prod V) ρ)) r) :
    UpperRankLE (supp ρ) r := by
  rw [supp_lift,upperRank_image_iff] at h
  rw [upperRank_iff_kets]
  intro x hx
  have hr := h x hx
  rw [output_eq_left,lift_left,rank_lift,rank_left] at hr
  exact hr

end StrongAdditivity
