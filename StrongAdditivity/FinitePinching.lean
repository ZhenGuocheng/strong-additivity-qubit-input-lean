import StrongAdditivity.Pinching
import StrongAdditivity.ShiftChoice

/-! # Dimension-independent spectral rounding for a finite list of test matrices -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped Matrix.Norms.L2Operator

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq A] {X : CMatrix A} {t : ℝ}

theorem pinching_exists (hx : X.IsHermitian) (Y : I → CMatrix A) (ht : 0 < t)
    (hc : ∑ i, hsSq (commMat X (Y i)) ≤ t^4) :
    ∃ P : Pinching A, ‖X-P.round‖ ≤ √t+t ∧
      (∀ Z : CMatrix A, X * Z = Z * X → P.cut Z = Z) ∧
      ∀ i, hsSq (Y i - P.cut (Y i)) ≤ t^2 + √t * ∑ k, hsSq (Y k) := by
  let U := hx.eigenvectorUnitary
  let d := hx.eigenvalues
  have hd : inFrame U X = realDiag d := hermitian_frame hx
  obtain ⟨n,hn,hi,hw⟩ := offset_size ht
  obtain ⟨p,hp⟩ := offset_choice ht hn d (fun i => inFrame U (Y i))
  let P : Pinching A := ⟨U,binLabels t n p d,binValue t n p⟩
  refine ⟨P,?_,?_,?_⟩
  · rw [← norm_inFrame U,inFrame_sub,hd]
    have he : inFrame U P.round = realDiag (fun i => P.value (P.label i)) := in_out_frame _ _
    rw [he]
    have hr : realDiag d - realDiag (fun i => P.value (P.label i)) =
        realDiag (fun i => d i - P.value (P.label i)) := by
      ext i j
      by_cases h : i = j <;> simp [realDiag,h]
    rw [hr]
    exact (realDiag_norm (by positivity : 0 ≤ (n:ℝ)*t) fun i =>
      binValue_error hn ht p (d i)).trans hw
  · intro Z hz
    apply inFrame_inj P.U
    rw [Pinching.cut,in_out_frame]
    exact binMask_fixed (d := d) (binIndex t n p) (by
      change realDiag d * inFrame U Z = inFrame U Z * realDiag d
      rw [← hd,← inFrame_mul,← inFrame_mul,hz])
  · intro i
    rw [← hsSq_frame P.U,inFrame_sub,Pinching.cut,in_out_frame]
    refine (hp i).trans ?_
    simp only [← hd,← commMat_frame,hsSq_frame]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right hi (Finset.sum_nonneg fun _ _ => hsSq_nonneg _))
    rw [← div_eq_inv_mul,div_le_iff₀ (sq_pos_of_pos ht)]
    exact hc.trans_eq (by ring)

end StrongAdditivity
