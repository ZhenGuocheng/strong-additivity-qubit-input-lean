import StrongAdditivity.GramSandwich
import StrongAdditivity.SpectralSum

/-! # Uniform control of the logarithmic gradient at a singular Gram matrix -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]

theorem log_shift_comparison {H X : CMatrix A} (hh : H.PosDef) (hx : X.PosSemidef) :
    let D := cfc Real.log H - cfc Real.log X
    trPair (Dᴴ * D) X ≤ trPair H⁻¹ ((H - X) * (H - X)ᴴ) := by
  let U := hh.isHermitian.eigenvectorUnitary
  let V := hx.isHermitian.eigenvectorUnitary
  have hH := hermitian_frame hh.isHermitian
  have hX := hermitian_frame hx.isHermitian
  dsimp only
  rw [spectral_right U hX, spectral_left V (frame_inverse hh hH hh.eigenvalues_pos)]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [between_cfc_diff hH hX, map_mul, Complex.normSq_ofReal, ← sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (log_slope_square (hh.eigenvalues_pos i)
    (hx.eigenvalues_nonneg j)) (Complex.normSq_nonneg _)

theorem log_shift_trace {H X : CMatrix A} (hh : H.PosDef) (hx : X.PosSemidef)
    (he : X ≤ H) :
    let D := cfc Real.log H - cfc Real.log X
    trPair (Dᴴ * D) X ≤ (H - X).trace.re := by
  apply (log_shift_comparison hh hx).trans
  have h := compression_inverse_le hh (sub_nonneg.mpr he) (sub_le_self H hx.nonneg)
  rw [trPair, Matrix.conjTranspose_sub, hh.isHermitian.eq, hx.isHermitian.eq,
    ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  exact trace_mono_re h

def gamma (M : Matrix A B ℂ) := cfc Real.log (M * Mᴴ) * M

theorem gamma_shift (M : Matrix A B ℂ) {H : CMatrix A} (hh : H.PosDef)
    (he : M * Mᴴ ≤ H) :
    hsSq (cfc Real.log H * M - gamma M) ≤ (H - M * Mᴴ).trace.re := by
  rw [gamma, ← Matrix.sub_mul, hsSq_left]
  exact log_shift_trace hh (posSemidef_self_mul_conjTranspose _) he

theorem gamma_reg (M : Matrix A B ℂ) {ε : ℝ} (hε : 0 < ε) :
    hsSq (cfc Real.log (M * Mᴴ + ε • (1 : CMatrix A)) * M - gamma M) ≤
      ε * Fintype.card A := by
  have hp := posSemidef_self_mul_conjTranspose M
  have hh := PosDef.posSemidef_add hp (PosDef.one.smul hε)
  simpa [Matrix.trace_smul] using
    gamma_shift M hh (le_add_of_nonneg_right (smul_nonneg hε.le zero_le_one))

end StrongAdditivity
