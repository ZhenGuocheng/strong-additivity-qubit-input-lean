import StrongAdditivity.LogOnSupport
import StrongAdditivity.ProbeInvertible
import StrongAdditivity.LabelIsometry

/-! # Functional calculus on the repeated row and column references -/

noncomputable section
namespace StrongAdditivity.RelativeLog
open QIT Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

open IntegralProbe
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {f : B → CMatrix A}

theorem on_labels (h : ∀ b, (f b).IsHermitian) (g : ℝ → ℝ) :
    cfc g (labelOp f) = labelOp (fun i => cfc g (f i)) := by
  let V := fun i => ((h i).eigenvectorUnitary : CMatrix A)
  have hu := labelOp_isometry (M := V) (fun i => (h i).eigenvectorUnitary.2.1)
  let U : BasisU (B × A) := ⟨labelOp V,Unitary.mem_iff.mpr ⟨hu,mul_eq_one_comm.mp hu⟩⟩
  have hh {M : B → CMatrix A} {d : B → A → ℝ}
      (he : ∀ i, inFrame (h i).eigenvectorUnitary (M i) = realDiag (d i)) :
      inFrame U (labelOp M) = realDiag (fun x => d x.1 x.2) := by
    change (labelOp V)ᴴ * labelOp M * labelOp V = _
    rw [labelOp_adj,labelOp_mul,labelOp_mul]
    have hl (i) : (V i)ᴴ * M i * V i = realDiag (d i) := he i
    simp_rw [hl]
    ext ⟨b,x⟩ ⟨e,y⟩
    by_cases h' : b = e <;> simp [labelOp,realDiag,h',Matrix.diagonal_apply]
  apply inFrame_inj U
  rw [frame_cfc (hh (fun i => hermitian_frame (h i)) (d := fun i => (h i).eigenvalues))]
  exact (hh (M := fun i => cfc g (f i)) (d := fun i j => g ((h i).eigenvalues j))
    (fun i => frame_cfc (hermitian_frame (h i)) g)).symm

theorem labels_definite (h : ∀ b, (f b).PosDef) : (labelOp f).PosDef := by
  have hm := labelOp_mono (N := fun _ => 0) (fun i => (h i).posSemidef.nonneg)
  rw [show labelOp (fun _ : B => (0 : CMatrix A)) = 0 by ext; simp [labelOp]] at hm
  exact (nonneg_iff_posSemidef.mp hm).posDef_iff_isUnit.mpr (unit_labels (fun i => (h i).isUnit))



theorem repeated (A : Type) [Fintype A] [DecidableEq A] {F : CMatrix B}
    (h : F.IsHermitian) (g : ℝ → ℝ) :
    cfc g (F ⊗ₖ (1 : CMatrix A)) = cfc g F ⊗ₖ (1 : CMatrix A) := by
  let V := h.eigenvectorUnitary
  have hi : inFrame (1 : BasisU A) 1 = realDiag (fun _ => 1) := by simp [realDiag]
  have he := hermitian_frame h
  have hs := frame_tensor V (1 : BasisU A) F 1
  unfold V at hs
  rw [hi, he, diag_tensor] at hs
  apply inFrame_inj (tensorBasis V (1 : BasisU A))
  rw [frame_cfc hs,frame_tensor,hi,frame_cfc he,diag_tensor]
  simp only [mul_one]

theorem label_tensor {K : Matrix B B ℂ} {M : CMatrix A}
    (h : ∀ b e, K b e ≠ 0 → f b = M) :
    labelOp f * (K ⊗ₖ (1 : CMatrix A)) = K ⊗ₖ M := by
  ext ⟨b,x⟩ ⟨e,y⟩
  rw [labelOp_apply]
  by_cases he : K b e = 0
  · simp [he]
  simp [h b e he,Matrix.one_apply,mul_ite]
  exact mul_comm _ _

omit [Fintype A] [DecidableEq A] [Fintype B] in
theorem adj_labels (h : ∀ i, (f i).IsHermitian) : (labelOp f).IsHermitian := by
  rw [Matrix.IsHermitian,labelOp_adj]
  exact congrArg labelOp (funext fun i => (h i).eq)

end StrongAdditivity.RelativeLog
