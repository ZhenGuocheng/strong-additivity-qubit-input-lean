import StrongAdditivity.MixedFrame
import StrongAdditivity.TraceOrder
import StrongAdditivity.LogMean
import StrongAdditivity.SpectralProjection

/-! # Weighted Hilbert–Schmidt sums in two spectral bases -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem sum_between (U : BasisU A) (V : BasisU B) (Z : Matrix A B ℂ) :
    hsSq Z = ∑ i, ∑ j, Complex.normSq (between U V Z i j) := by
  rw [hsSq, between_trace U V, between_adj]
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

theorem spectral_left {U : BasisU A} (V : BasisU B) {X : CMatrix A} {d : A → ℝ}
    (hs : inFrame U X = realDiag d) (Z : Matrix A B ℂ) :
    trPair X (Z * Zᴴ) = ∑ i, ∑ j, d i * Complex.normSq (between U V Z i j) := by
  rw [trPair, ← Matrix.mul_assoc, between_trace U V, between_adj]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [between_left V hs, Matrix.conjTranspose_apply, mul_assoc, Complex.star_def,
    Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem spectral_right (U : BasisU A) {V : BasisU B} {Y : CMatrix B} {d : B → ℝ}
    (hs : inFrame V Y = realDiag d) (Z : Matrix A B ℂ) :
    trPair (Zᴴ * Z) Y = ∑ i, ∑ j, d j * Complex.normSq (between U V Z i j) := by
  rw [trPair, Matrix.mul_assoc, Matrix.trace_mul_comm, between_trace U V, between_adj]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [between_right U hs, Matrix.conjTranspose_apply, mul_comm _ (d j : ℂ), mul_assoc,
    Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem log_slope_square {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    b * (dslope Real.log b a) ^ 2 ≤ a⁻¹ := by
  rcases hb.eq_or_lt with h | h
  · simp [← h, ha.le]
  obtain ⟨hl,hu⟩ := log_diff_bounds h ha
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hu 2) hb).trans
  rw [div_pow, mul_pow, Real.sq_sqrt hb, Real.sq_sqrt ha.le]
  field_simp
  exact le_rfl

end StrongAdditivity
