import StrongAdditivity.Frame
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # A unitary eigenbasis obtained from the argument on a finite spectrum -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix NormedSpace Complex Unitary
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A]

theorem unitary_log (U : BasisU A) :
    ∃ H : CMatrix A, H.IsHermitian ∧ NormedSpace.exp (I • H) = (U : CMatrix A) := by
  have hc : ContinuousOn arg (spectrum ℂ (U : CMatrix A)) :=
    (Matrix.finite_spectrum _).continuousOn _
  refine ⟨cfc (ofReal ∘ arg : ℂ → ℂ) (U : CMatrix A), IsSelfAdjoint.cfc_arg _, ?_⟩
  rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp_smul .., ← cfc_comp' ..]
  conv_rhs => rw [← cfc_id' ℂ (U : CMatrix A)]
  congr! 1 with z hz
  have hn : ‖z‖ = 1 := spectrum.norm_eq_one_of_unitary U.2 hz
  have he : I * z.arg = Complex.log z :=
    Complex.ext (by simp [Complex.log_re, hn]) (by simp [Complex.log_im])
  have hne : z ≠ 0 := by intro h; simp [h] at hn
  simpa [← Complex.exp_eq_exp_ℂ, he] using Complex.exp_log hne

theorem unitary_spectral (U : BasisU A) :
    ∃ (V : BasisU A) (z : A → ℂ), (∀ i, ‖z i‖ = 1) ∧
      (U : CMatrix A) * (V : CMatrix A) = (V : CMatrix A) * diagonal z := by
  obtain ⟨H,hH,he⟩ := unitary_log U
  let V := hH.eigenvectorUnitary
  let d := hH.eigenvalues
  let z := fun i => Complex.exp (I * d i)
  refine ⟨V, z, fun i => by simp [z, Complex.norm_exp], ?_⟩
  let W : (CMatrix A)ˣ := ⟨V, star (V : CMatrix A), V.2.2, V.2.1⟩
  have hh : I • H = (W : CMatrix A) * diagonal (fun i => I * d i) * ↑W⁻¹ := by
    have h₀ : H = outFrame V (realDiag d) := by
      change H = outFrame hH.eigenvectorUnitary (realDiag hH.eigenvalues)
      rw [← hermitian_frame hH, out_in_frame]
    rw [h₀]
    have hd : diagonal (fun i => I * d i) = I • realDiag d := by
      ext i j
      by_cases he : i = j <;> simp [realDiag, he]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  rw [← he, hh, Matrix.exp_units_conj, Matrix.exp_diagonal]
  have hz : NormedSpace.exp (fun i => I * d i) = z := by
    funext i
    simp [z, Complex.exp_eq_exp_ℂ]
  rw [hz]
  change (V : CMatrix A) * diagonal z * star (V : CMatrix A) * (V : CMatrix A) = _
  rw [Matrix.mul_assoc _ (star _), V.2.1, Matrix.mul_one]

end StrongAdditivity
