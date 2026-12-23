import StrongAdditivity.ProbeInvertible
import StrongAdditivity.FrameOrder
import StrongAdditivity.SpectralCut

/-! # Completing the zero eigenspace of the coefficient Gram matrix -/

noncomputable section
namespace StrongAdditivity.RelativeLog
open QIT Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    {F : CMatrix A}

def nullWeight (x : ℝ) := if x = 0 then (1:ℝ) else 0

def patch (F : CMatrix A) := cfc nullWeight F

theorem patch_eq (hf : F.PosSemidef) :
    patch F * patch F = patch F ∧ patch F * F = 0 := by
  let U := hf.isHermitian.eigenvectorUnitary
  have hd := hermitian_frame hf.isHermitian
  constructor
  · apply inFrame_inj U
    rw [patch,inFrame_mul,frame_cfc hd,realDiag_mul]
    congr 1
    funext i
    simp only [nullWeight]
    split <;> simp
  apply inFrame_inj U
  rw [patch,inFrame_mul,frame_cfc hd,hd,realDiag_mul]
  ext i j
  by_cases he : i = j
  · subst j; simp [inFrame,realDiag,nullWeight,ite_mul]
  simp [inFrame,realDiag,he]

theorem patch_nonneg (hf : F.PosSemidef) : 0 ≤ patch F := by
  let U := hf.isHermitian.eigenvectorUnitary
  apply (inFrame_mono_iff U).mp
  rw [patch,frame_cfc (hermitian_frame hf.isHermitian)]
  simp only [show inFrame U 0 = 0 by simp [inFrame],nonneg_iff_posSemidef,realDiag,
    Matrix.posSemidef_diagonal_iff]
  intro i
  simp [nullWeight]
  split <;> norm_num

theorem patch_definite (hf : F.PosSemidef) : (F + patch F).PosDef := by
  let U := hf.isHermitian.eigenvectorUnitary
  let d := hf.isHermitian.eigenvalues
  let g := fun i => d i + nullWeight (d i)
  have hg (i) : 0 < g i := by
    unfold g nullWeight
    by_cases h : d i = 0
    · simp [h]
    simpa [h] using lt_of_le_of_ne (hf.eigenvalues_nonneg i) (Ne.symm h)
  have he : inFrame U (F + patch F) = realDiag g := by
    have hd := hermitian_frame hf.isHermitian
    rw [inFrame_add,patch,hd,frame_cfc hd]
    ext i j
    by_cases h : i = j <;> simp [h,realDiag,g,d]
  apply (nonneg_iff_posSemidef.mp (add_nonneg hf.nonneg (patch_nonneg hf))).posDef_iff_isUnit.mpr
  apply IntegralProbe.unit_of_inverse (Z := outFrame U (realDiag fun i => (g i)⁻¹))
  apply inFrame_inj U
  rw [inFrame_mul,he,in_out_frame,realDiag_mul,inFrame_one,← realDiag_one]
  exact congrArg realDiag (funext fun i => mul_inv_cancel₀ (hg i).ne')

omit [DecidableEq A] in
theorem annihilate {P : CMatrix A} {K : Matrix A B ℂ}
    (hz : P * F = 0) (hk : K*Kᴴ ≤ F) : P*K = 0 := by
  apply Matrix.self_mul_conjTranspose_eq_zero.mp
  apply le_antisymm _ (posSemidef_self_mul_conjTranspose _).nonneg
  have he := conj_mono' hk P
  rw [hz,Matrix.zero_mul] at he
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc P K]
  exact he

end StrongAdditivity.RelativeLog
