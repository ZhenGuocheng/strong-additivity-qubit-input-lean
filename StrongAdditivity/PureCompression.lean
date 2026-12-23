import StrongAdditivity.KernelProjection

/-! # Trace pairing on a one-dimensional subspace -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]
  {X Y P Q T V W : CMatrix A} {a b s r δ μ : ℝ}

/-- Compression of a Hermitian matrix to a one-dimensional projection. -/
theorem pure_compress (x : PureVector A) (hb : T.IsHermitian) :
    x.state.matrix * T * x.state.matrix = trPair x.state.matrix T • x.state.matrix := by
  have hc : star (x.state.matrix * T).trace = (x.state.matrix * T).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,hb.eq,x.state.pos.isHermitian.eq,trace_mul_comm]
  have he : ((trPair x.state.matrix T : ℝ) : ℂ) = (x.state.matrix*T).trace :=
    Complex.conj_eq_iff_re.mp hc
  rw [← Complex.coe_smul,he]
  simp only [PureVector.state_matrix,rankOneMatrix]
  rw [vecMulVec_mul,vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_comm x.amp]
  ext i j
  simp only [vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem pure_weight (x : PureVector A) (h : 0 ≤ X) (h' : X ≤ r • (1:CMatrix A)) :
    0 ≤ trPair x.state.matrix X ∧ trPair x.state.matrix X ≤ r := by
  have he : trPair x.state.matrix 1 = 1 := by
    rw [trPair,Matrix.mul_one,x.state.trace_re_eq_one]
  have hh := trPair_mono x.state.pos.nonneg h'
  rw [trPair_smul,he,mul_one] at hh
  exact ⟨trPair_nonneg x.state.pos.nonneg h,hh⟩

theorem kernel_weight (hx : X.IsHermitian) (x : PureVector A) :
    0 ≤ trPair x.state.matrix (kerPart X) ∧ trPair x.state.matrix (kerPart X) ≤ 1 :=
  pure_weight x (ker_le hx).1 (by rw [one_smul]; exact (ker_le hx).2)

end StrongAdditivity.IntegralProbe
