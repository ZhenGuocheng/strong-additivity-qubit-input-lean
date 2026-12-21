import StrongAdditivity.XLogX

/-! # Spectral coordinates for traces and products -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]

abbrev BasisU (A : Type) [Fintype A] [DecidableEq A] := Matrix.unitaryGroup A ℂ

def inFrame (U : BasisU A) (X : CMatrix A) := star (U : CMatrix A) * X * (U : CMatrix A)

def outFrame (U : BasisU A) (X : CMatrix A) := (U : CMatrix A) * X * star (U : CMatrix A)

def realDiag (d : A → ℝ) : CMatrix A := Matrix.diagonal (fun i => (d i : ℂ))

variable (U : BasisU A) (X Y : CMatrix A)

@[simp] theorem in_out_frame : inFrame U (outFrame U X) = X := by
  simp only [inFrame, outFrame, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, one_mul]
  rw [Matrix.mul_assoc, Unitary.coe_star_mul_self, mul_one]

@[simp] theorem out_in_frame : outFrame U (inFrame U X) = X := by
  simp only [inFrame, outFrame, ← Matrix.mul_assoc, U.2.2, one_mul]
  rw [Matrix.mul_assoc, U.2.2, mul_one]

@[simp] theorem inFrame_mul : inFrame U (X * Y) = inFrame U X * inFrame U Y := by
  simp only [inFrame, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U : CMatrix A) (star _), U.2.2, one_mul]

@[simp] theorem inFrame_add : inFrame U (X + Y) = inFrame U X + inFrame U Y := by
  simp only [inFrame, Matrix.mul_add, Matrix.add_mul]

@[simp] theorem inFrame_sub : inFrame U (X - Y) = inFrame U X - inFrame U Y := by
  simp only [inFrame, Matrix.mul_sub, Matrix.sub_mul]

@[simp] theorem inFrame_smul {R : Type} [Monoid R] [DistribMulAction R ℂ] [SMulCommClass R ℂ ℂ]
    [IsScalarTower R ℂ ℂ] (c : R) :
    inFrame U (c • X) = c • inFrame U X := by
  simp only [inFrame, Matrix.mul_smul, Matrix.smul_mul]

@[simp] theorem inFrame_adjoint : inFrame U Xᴴ = (inFrame U X)ᴴ := by
  simp [inFrame, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]

@[simp] theorem inFrame_one : inFrame U 1 = 1 := by
  simp only [inFrame, mul_one, Unitary.coe_star_mul_self]

@[simp] theorem inFrame_trace : (inFrame U X).trace = X.trace := by
  rw [inFrame, Matrix.trace_mul_cycle, U.2.2, one_mul]

@[simp] theorem outFrame_trace : (outFrame U X).trace = X.trace := by
  rw [outFrame, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

@[simp] theorem inFrame_scalar (a : ℝ) :
    inFrame U (algebraMap ℝ (CMatrix A) a) = realDiag (fun _ => a) := by
  rw [Algebra.algebraMap_eq_smul_one, inFrame_smul, inFrame_one]
  ext i j
  simp [realDiag, Matrix.diagonal_apply, Matrix.one_apply, Complex.real_smul]

theorem frame_cfc {U : BasisU A} {X : CMatrix A} {d : A → ℝ}
    (hs : inFrame U X = realDiag d) (f : ℝ → ℝ) :
    inFrame U (cfc f X) = realDiag (fun i => f (d i)) := by
  have he : X = outFrame U (realDiag d) := by rw [← hs, out_in_frame]
  rw [he, outFrame, realDiag, cfc_unitary_conj_diagonal_ofReal]
  exact in_out_frame U _

theorem hermitian_frame {X : CMatrix A} (h : X.IsHermitian) :
    inFrame h.eigenvectorUnitary X = realDiag h.eigenvalues := by
  have he : X = outFrame h.eigenvectorUnitary (realDiag h.eigenvalues) := by
    simpa [outFrame, realDiag, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      h.spectral_theorem
  exact (congrArg (inFrame h.eigenvectorUnitary) he).trans (in_out_frame _ _)

end StrongAdditivity
