import StrongAdditivity.FrequencyScalar
import StrongAdditivity.UnitarySpectrum
import StrongAdditivity.ExpDerivative
import StrongAdditivity.PowerCommutator

/-! # Unitary exponential and imaginary powers in a spectral frame -/

noncomputable section
namespace StrongAdditivity.Frequency
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A] {L X : CMatrix A}

def flow (L : CMatrix A) (t : ℝ) : CMatrix A :=
  NormedSpace.exp ((Complex.I * (t:ℂ)) • L)

def power (X : CMatrix A) (t : ℝ) := flow (cfc Real.log X) t

theorem flow_diag {U : BasisU A} {d : A → ℝ} (he : inFrame U L = realDiag d) (t : ℝ) :
    inFrame U (flow L t) = diagonal (fun i => wave t (d i)) := by
  let W : (CMatrix A)ˣ := ⟨U, star (U : CMatrix A), U.2.2, U.2.1⟩
  let z := Complex.I * (t:ℂ)
  have hh : z • L = (W : CMatrix A) * diagonal (fun i => z * d i) * ↑W⁻¹ := by
    have h₀ : L = outFrame U (realDiag d) := by rw [← he,out_in_frame]
    have hd : diagonal (fun i => z * d i) = z • realDiag d := by
      ext i j
      by_cases h : i = j <;> simp [realDiag,h]
    rw [h₀,hd,Matrix.mul_smul,Matrix.smul_mul]
    rfl
  rw [flow,hh,Matrix.exp_units_conj,Matrix.exp_diagonal]
  have hz : NormedSpace.exp (fun i => z * d i) = fun i => wave t (d i) := by
    funext i
    simp [z,wave,Complex.exp_eq_exp_ℂ,mul_assoc]
  rw [hz]
  exact in_out_frame U _

theorem power_diag (hx : X.PosDef) (t : ℝ) :
    inFrame hx.isHermitian.eigenvectorUnitary (power X t) =
      diagonal (fun i => wave t (Real.log (hx.isHermitian.eigenvalues i))) :=
  flow_diag (frame_cfc (hermitian_frame hx.isHermitian) Real.log) t

@[simp] theorem flow_zero (L : CMatrix A) : flow L 0 = 1 := by simp [flow]

theorem flow_adj (hl : L.IsHermitian) (t : ℝ) : (flow L t)ᴴ = flow L (-t) := by
  apply inFrame_inj hl.eigenvectorUnitary
  rw [inFrame_adjoint,flow_diag (hermitian_frame hl),flow_diag (hermitian_frame hl)]
  simp [Matrix.diagonal_conjTranspose]

theorem flow_add (hl : L.IsHermitian) (t r : ℝ) : flow L (t+r) = flow L t * flow L r := by
  apply inFrame_inj hl.eigenvectorUnitary
  simp only [inFrame_mul,flow_diag (hermitian_frame hl),Matrix.diagonal_mul_diagonal,wave_add]

theorem flow_unit (hl : L.IsHermitian) (t : ℝ) :
    (flow L t)ᴴ * flow L t = 1 ∧ flow L t * (flow L t)ᴴ = 1 := by
  rw [flow_adj hl,← flow_add hl,← flow_add hl,neg_add_cancel,add_neg_cancel,flow_zero]
  exact ⟨rfl,rfl⟩

theorem flow_comm (hl : L.IsHermitian) (t : ℝ) : L * flow L t = flow L t * L := by
  apply inFrame_inj hl.eigenvectorUnitary
  rw [inFrame_mul,inFrame_mul,flow_diag (hermitian_frame hl),hermitian_frame hl,
    realDiag,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i => mul_comm _ _)

theorem power_root (hx : X.PosDef) (t : ℝ) :
    power X t * CFC.sqrt X = CFC.sqrt X * power X t := by
  apply inFrame_inj hx.isHermitian.eigenvectorUnitary
  rw [inFrame_mul,inFrame_mul,power_diag hx,← halfPower_one hx,halfPower_diag hx,
    realDiag,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i => mul_comm _ _)

end StrongAdditivity.Frequency
