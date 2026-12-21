import StrongAdditivity.SVDCompression
import StrongAdditivity.CfcIntertwine
import StrongAdditivity.TwoCopy

/-! # Left and right spectral calculations in a compact singular basis -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    {V Z : Matrix D F ℂ} {r : ℝ}

namespace SVDBasis
variable (s : SVDBasis V)

theorem left_gram :
    V * Vᴴ = s.L.matrix * realDiag s.vals * s.L.matrixᴴ := by
  conv_lhs => rw [s.eqn]
  rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    Matrix.mul_assoc _ s.R.matrixᴴ,s.R.isometry,Matrix.mul_one,conjTranspose_mul,
    realDiag_adjoint,← Matrix.mul_assoc,Matrix.mul_assoc s.L.matrix,realDiag_mul]
  rw [show (fun i => s.d i * s.d i) = s.vals from funext fun i => (sq _).symm]

theorem right_gram :
    Vᴴ * V = s.R.matrix * realDiag s.vals * s.R.matrixᴴ := by
  conv_lhs => rw [s.eqn]
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
    realDiag_adjoint,← Matrix.mul_assoc, Matrix.mul_assoc s.R.matrix,
    Matrix.mul_assoc (realDiag s.d),← Matrix.mul_assoc s.L.matrixᴴ,
    s.L.isometry,Matrix.one_mul,realDiag_mul]
  rw [show (fun i => s.d i * s.d i) = s.vals from funext fun i => (sq _).symm]

theorem trace_vals : hsSq V = ∑ i, s.vals i := by
  rw [hsSq,s.left_gram, Matrix.trace_mul_comm,← Matrix.mul_assoc,s.L.isometry,Matrix.one_mul]
  simp [realDiag,Matrix.trace,Complex.re_sum]

theorem left_cfc (f : ℝ → ℝ) :
    cfc f (V * Vᴴ) * s.L.matrix = s.L.matrix * realDiag (fun i => f (s.vals i)) := by
  have he : V * Vᴴ * s.L.matrix = s.L.matrix * realDiag s.vals := by
    rw [s.left_gram,Matrix.mul_assoc _ s.L.matrixᴴ,s.L.isometry,Matrix.mul_one]
  rw [← cfc_realDiag]
  exact cfc_intertwines (posSemidef_self_mul_conjTranspose _).isHermitian
    (realDiag_adjoint _) he f

theorem right_cfc (f : ℝ → ℝ) :
    cfc f (Vᴴ * V) * s.R.matrix = s.R.matrix * realDiag (fun i => f (s.vals i)) := by
  have he : Vᴴ * V * s.R.matrix = s.R.matrix * realDiag s.vals := by
    rw [s.right_gram,Matrix.mul_assoc _ s.R.matrixᴴ,s.R.isometry,Matrix.mul_one]
  rw [← cfc_realDiag]
  exact cfc_intertwines (posSemidef_conjTranspose_mul_self _).isHermitian
    (realDiag_adjoint _) he f

theorem right_compress (h : RelativeGram V Z r) :
    (s.coord Z)ᴴ * s.coord Z ≤ r • realDiag s.vals := by
  have he := conj_mono h.right s.R.matrix
  rw [Matrix.mul_smul,Matrix.smul_mul,s.right_gram,
    ← Matrix.mul_assoc _ (s.R.matrix * _),← Matrix.mul_assoc s.R.matrixᴴ s.R.matrix,
    s.R.isometry,Matrix.one_mul,Matrix.mul_assoc _ s.R.matrixᴴ,
    s.R.isometry,Matrix.mul_one] at he
  rw [coord,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc] at he ⊢
  rw [← Matrix.mul_assoc s.L.matrix,← Matrix.mul_assoc (s.L.matrix * _),s.left_support h]
  exact he

theorem left_compress (h : RelativeGram V Z r) :
    s.coord Z * (s.coord Z)ᴴ ≤ r • realDiag s.vals := by
  have he := conj_mono h.left s.L.matrix
  rw [Matrix.mul_smul,Matrix.smul_mul,s.left_gram,
    ← Matrix.mul_assoc _ (s.L.matrix * _),← Matrix.mul_assoc s.L.matrixᴴ s.L.matrix,
    s.L.isometry,Matrix.one_mul,Matrix.mul_assoc _ s.L.matrixᴴ,
    s.L.isometry,Matrix.mul_one] at he
  rw [coord,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc] at he ⊢
  rw [← Matrix.mul_assoc s.R.matrix,← Matrix.mul_assoc Z (s.R.matrix * _),
    ← Matrix.mul_assoc Z,s.right_support h]
  exact he

theorem compress_trial (h : RelativeGram V Z r) (b t : ℝ) :
    G (twoCopy V Z b t) = G (twoCopy (realDiag s.d) (s.coord Z) b t) := by
  have he := G_twoCopy_embed (realDiag s.d) (s.coord Z) s.L s.R b t
  rwa [← s.eqn,s.embed_coord h] at he

end SVDBasis
end StrongAdditivity
