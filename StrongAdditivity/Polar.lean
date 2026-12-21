import StrongAdditivity.ThinFactor
import QIT.States.Purification.GramFactorization

/-! # Polar alignment and spectral generalized inverses -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]

def isoUnitary (V : ReferenceIsometry A A) : BasisU A :=
  ⟨V.matrix, by
    rw [Unitary.mem_iff]
    exact ⟨V.isometry, mul_eq_one_comm.mp V.isometry⟩⟩

theorem polar_right (X : CMatrix A) :
    ∃ W : BasisU A, (X * (W : CMatrix A)).PosSemidef := by
  let S := CFC.sqrt (X * Xᴴ)
  have hp : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have he : X * Xᴴ = S * Sᴴ := by
    rw [hp.isHermitian.eq]
    exact (CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_self_mul_conjTranspose X).nonneg).symm
  obtain ⟨V, hV⟩ := ReferenceIsometry.exists_eq_mul_transpose_of_mul_conjTranspose_eq
    X S he le_rfl
  have hu : V.matrixᵀ * (V.matrixᵀ)ᴴ = 1 := by
    change V.matrixᵀ * V.matrixᴴᵀ = 1
    rw [← Matrix.transpose_mul, V.isometry, Matrix.transpose_one]
  refine ⟨isoUnitary ⟨V.matrixᵀ, mul_eq_one_comm.mp hu⟩, ?_⟩
  change (X * V.matrixᵀ).PosSemidef
  rwa [← hV]

theorem inFrame_inj (U : BasisU A) : Function.Injective (inFrame U) :=
  Function.LeftInverse.injective (out_in_frame U)

theorem generalized_inverse {H : CMatrix A} (hh : H.IsHermitian) :
    ∃ P : CMatrix A, P.IsHermitian ∧ H * P * H = H ∧ P * H * P = P := by
  let U := hh.eigenvectorUnitary
  let d := hh.eigenvalues
  let P := outFrame U (realDiag (fun i => (d i)⁻¹))
  have hH : inFrame U H = realDiag d := hermitian_frame hh
  have hP : inFrame U P = realDiag (fun i => (d i)⁻¹) := in_out_frame _ _
  refine ⟨P, ?_, ?_, ?_⟩
  · change Pᴴ = P
    apply inFrame_inj U
    rw [inFrame_adjoint, hP, realDiag_adjoint]
  · apply inFrame_inj U
    simp only [inFrame_mul, hH, hP, realDiag_mul]
    congr 1
    funext i
    by_cases h : d i = 0 <;> simp [h]
  · apply inFrame_inj U
    simp only [inFrame_mul, hH, hP, realDiag_mul]
    congr 1
    funext i
    by_cases h : d i = 0 <;> simp [h]

end StrongAdditivity
