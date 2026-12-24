import StrongAdditivity.PaddedGram
import StrongAdditivity.FrameDecoder

/-! # Inverse estimates and the two orientations of the signed pair -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker

theorem label_inverse {T : CMatrix Bool} {l : ℝ}
    (hl : 0 < l) (h : l • (1:CMatrix Bool) ≤ Tᴴ * T) :
    IsUnit T ∧ T⁻¹ * (T⁻¹)ᴴ ≤ l⁻¹ • (1:CMatrix Bool) := by
  have hh := (pd_of_lower hl h).isUnit
  have hu := isUnit_of_mul_isUnit_right hh
  have he : CoefficientFrame.decoder T = T⁻¹ := by
    have hg := congrArg (fun X => X * T⁻¹) (CoefficientFrame.decode hl h)
    change CoefficientFrame.decoder T * T * T⁻¹ = 1 * T⁻¹ at hg
    rwa [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      Matrix.mul_one,Matrix.one_mul] at hg
  refine ⟨hu,?_⟩
  rw [← he]
  exact CoefficientFrame.decoder_bound hl h

variable {l t : Segment}

theorem three_inverses (hl : 0 < l.val) (hl' : l.val ≤ 1/2) (z : Parameter) :
    ∀ T ∈ ({shear z,(root z)ᴴ,signFactor l} : Set (CMatrix Bool)),
      IsUnit T ∧ T⁻¹ * (T⁻¹)ᴴ ≤ l.val⁻¹ • (1:CMatrix Bool) := by
  intro T ht
  apply label_inverse hl
  rcases ht with rfl | rfl | rfl
  · exact (smul_le_smul_of_nonneg_right hl' zero_le_one).trans (shear_bounds z).1
  · rw [Matrix.conjTranspose_conjTranspose,root_gram]
    exact correlation_lower z hl'
  · rw [sign_factor l.property]
    exact (smul_le_smul_of_nonneg_right (show l.val ≤ 2*l.val by linarith)
      zero_le_one).trans (sign_gram_bounds hl').1

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (m : Matching I) (i : I) (Y : I → CMatrix A)

theorem sign_column (l t : Segment) :
    combine (adjBlocks (signCoeffs m i t l)) Y =
      labelOp (scaledPair (Y i) (Y (m.mate i)) t) *
      (signFactor l ⊗ₖ (1:CMatrix A))ᴴ := by
  have he := combine_adj (signCoeffs m i t l) (adjBlocks Y)
  rw [adjBlocks_adj,sign_form,signedBlock,Matrix.conjTranspose_mul,labelOp_adj] at he
  have hy : (fun j => (scaledPair (adjBlocks Y i) (adjBlocks Y (m.mate i)) t j)ᴴ) =
      scaledPair (Y i) (Y (m.mate i)) t := by
    funext j
    cases j <;> simp [scaledPair,adjBlocks]
  rw [hy] at he
  exact he

theorem sign_units (hl : 0 < l.val) (hl' : l.val ≤ 1/2) (ht : l.val ≤ t.val)
    (hy : ∀ j, IsUnit (Y j)) :
    IsUnit (combine (signCoeffs m i t l) Y) ∧ IsUnit (combine (adjBlocks (signCoeffs m i t l)) Y) := by
  have h₀ := (three_inverses hl hl' (coordinates (0,0)) (signFactor l) (by simp)).1
  have hh : IsUnit (labelOp (scaledPair (Y i) (Y (m.mate i)) t)) := by
    apply unit_labels
    intro j
    cases j
    · exact hy i
    · exact unit_scale (hy _) (Real.sqrt_pos.mpr (hl.trans_le ht))
  refine ⟨?_,?_⟩
  · rw [sign_form,signedBlock]
    exact (unit_tensor h₀).mul hh
  · rw [sign_column]
    exact hh.mul (unit_tensor h₀).star

end StrongAdditivity.IntegralProbe
