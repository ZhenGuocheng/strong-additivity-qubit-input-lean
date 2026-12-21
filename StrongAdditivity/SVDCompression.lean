import StrongAdditivity.SVDBasis
import StrongAdditivity.GramSandwich
import StrongAdditivity.HilbertSchmidt

/-! # Compression of a perturbation to the singular subspaces -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    {V Z : Matrix D F ℂ} {r : ℝ}

structure RelativeGram (V Z : Matrix D F ℂ) (r : ℝ) : Prop where
  left : Z * Zᴴ ≤ r • (V * Vᴴ)
  right : Zᴴ * Z ≤ r • (Vᴴ * V)

omit [DecidableEq D] [DecidableEq F] in
theorem RelativeGram.adj (h : RelativeGram V Z r) : RelativeGram Vᴴ Zᴴ r := by
  constructor <;> simp only [Matrix.conjTranspose_conjTranspose]
  · exact h.right
  · exact h.left

omit [DecidableEq D] [DecidableEq F] in
theorem RelativeGram.annihilate (h : RelativeGram V Z r) (P : CMatrix F) (hv : V * P = 0) :
    Z * P = 0 := by
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  refine le_antisymm ?_ (posSemidef_conjTranspose_mul_self _).nonneg
  have he := conj_mono h.right P
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc Pᴴ (Vᴴ * V),Matrix.mul_assoc Vᴴ,
    hv,Matrix.mul_zero,Matrix.mul_zero,smul_zero] at he
  rw [Matrix.conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using he

namespace SVDBasis
variable (s : SVDBasis V)

def vals (i : s.A) := (s.d i)^2

theorem vals_pos (i : s.A) : 0 < s.vals i := pow_pos (s.pos i) _

def coord (Z : Matrix D F ℂ) := s.L.matrixᴴ * Z * s.R.matrix

theorem coord_base : s.coord V = realDiag s.d := by
  unfold coord
  conv_lhs => arg 1; arg 2; rw [s.eqn]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,s.L.isometry,one_mul,Matrix.mul_assoc,s.R.isometry,mul_one]

theorem right_support (h : RelativeGram V Z r) : Z * s.R.matrix * s.R.matrixᴴ = Z := by
  have hx : V * (1-s.R.matrix*s.R.matrixᴴ) = 0 := by
    conv_lhs => arg 1; rw [s.eqn]
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,
      Matrix.mul_assoc (s.L.matrix * _),s.R.isometry,Matrix.mul_one,sub_self]
  have he := h.annihilate _ hx
  rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc] at he
  exact (sub_eq_zero.mp he).symm

theorem left_support (h : RelativeGram V Z r) : s.L.matrix * s.L.matrixᴴ * Z = Z := by
  have hx : Vᴴ * (1-s.L.matrix*s.L.matrixᴴ) = 0 := by
    conv_lhs => arg 1; rw [s.eqn]
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,realDiag_adjoint]
    rw [Matrix.mul_sub,Matrix.mul_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc s.L.matrixᴴ, s.L.isometry,Matrix.one_mul,sub_self]
  have he := congrArg Matrix.conjTranspose (h.adj.annihilate _ hx)
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_zero,
    Matrix.sub_mul, Matrix.one_mul] at he
  exact (sub_eq_zero.mp he).symm

theorem embed_coord (h : RelativeGram V Z r) : s.L.matrix * s.coord Z * s.R.matrixᴴ = Z := by
  rw [coord,← Matrix.mul_assoc,← Matrix.mul_assoc,s.left_support h,s.right_support h]

theorem coord_mass (h : RelativeGram V Z r) : hsSq (s.coord Z) = hsSq Z := by
  have he := hsInner_isometries (s.coord Z) (s.coord Z) s.L s.R
  rw [s.embed_coord h,hsInner,hsInner,Matrix.trace_mul_comm,Matrix.trace_mul_comm (s.coord Z)ᴴ] at he
  exact congrArg Complex.re he.symm

end SVDBasis
end StrongAdditivity
