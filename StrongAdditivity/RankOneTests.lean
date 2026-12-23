import StrongAdditivity.PureCompression
import StrongAdditivity.Branches

/-! # Rank-one tests for inclusion of kernels -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]
  {X Y P Q T V W : CMatrix A} {a b s r δ μ : ℝ}

theorem pure_idempotent (x : PureVector A) : x.state.matrix * x.state.matrix = x.state.matrix := by
  have hh := pure_compress x (Matrix.isHermitian_one (n := A) (α := ℂ))
  rwa [Matrix.mul_one,trPair,Matrix.mul_one,x.state.trace_re_eq_one,one_smul] at hh

theorem pure_rotation (x : PureVector A) (U : BasisU A) :
    (x.state.matrix * (U : CMatrix A)) * (x.state.matrix * (U : CMatrix A))ᴴ =
      x.state.matrix := by
  rw [conjTranspose_mul,x.state.pos.isHermitian.eq,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (U : CMatrix A),show (U : CMatrix A)*(U : CMatrix A)ᴴ = 1 from U.2.2,
    Matrix.mul_one,pure_idempotent]

theorem pure_null_tests (hxy : ∀ x : PureVector A, X * x.state.matrix = 0 →
    Y * x.state.matrix = 0) (hw : X * W = 0) : Y * W = 0 := by
  apply Matrix.mulVec_injective
  funext v
  rw [Matrix.zero_mulVec,← Matrix.mulVec_mulVec]
  let w := W *ᵥ v
  change Y *ᵥ w = 0
  by_cases hz : w = 0
  · rw [hz,Matrix.mulVec_zero]
  have hp : 0 < mass w := (mass_nonneg w).lt_of_ne (Ne.symm (mt (mass_zero_iff w).mp hz))
  let x := PureVector.normalize w hp
  have norm_x : x.state.matrix = (mass w)⁻¹ • rankOneMatrix w := by
    dsimp only [x]
    erw [PureVector.normalize_state_matrix]
    rfl
  have hx : X * x.state.matrix = 0 := by
    rw [norm_x,Matrix.mul_smul,rankOneMatrix,mul_vecMulVec]
    rw [show X *ᵥ w = 0 by rw [show w = W *ᵥ v from rfl,Matrix.mulVec_mulVec,hw,Matrix.zero_mulVec]]
    simp
  have hy := hxy x hx
  rw [norm_x,Matrix.mul_smul] at hy
  have he : Y * rankOneMatrix w = 0 :=
    (smul_eq_zero.mp hy).resolve_left (inv_ne_zero hp.ne')
  apply (mass_zero_iff _).mp
  rw [mass,rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose,he,Matrix.zero_mul,
    trace_zero,Complex.zero_re]

end StrongAdditivity.IntegralProbe
