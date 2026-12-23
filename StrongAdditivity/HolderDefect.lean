import StrongAdditivity.BlockVariation
import StrongAdditivity.CommonReference
import StrongAdditivity.DilationHolder

/-! # Uniform Hölder estimate for the gradient of the homogeneous functional -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype E] [Fintype D] [DecidableEq D] [Fintype F]

omit [DecidableEq B] [DecidableEq D] in
theorem OrthogonalMap.HS_le {K : I → Matrix B E ℂ} {q : I → ℝ} (h : OrthogonalMap K q)
    (hq : ∀ i, q i ≤ 1) (Y : I → Matrix D F ℂ) :
    HS (combine K Y) ≤ √(tupleMass Y) := by
  apply Real.le_sqrt_of_sq_le
  rw [h.HS_sq_combine, tupleMass_eq]
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (hq i)

omit [DecidableEq D] [DecidableEq I] in
theorem tupleMass_nonneg (Y : I → Matrix D F ℂ) : 0 ≤ tupleMass Y := by
  rw [tupleMass_eq]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

omit [DecidableEq D] [DecidableEq I] in
theorem tupleMass_le {Y : I → Matrix D F ℂ} {a : ℝ} (h : ∀ i, HS (Y i) ≤ a) :
    tupleMass Y ≤ (Fintype.card I : ℝ) * a^2 := by
  rw [tupleMass_eq]
  simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => pow_le_pow_left₀ (HS_nonneg (Y i)) (h i) 2)

omit [DecidableEq D] in
theorem reference_trace (B : Type) [Fintype B] [DecidableEq B] (P : CMatrix D) :
    ((1 : CMatrix B) ⊗ₖ P).trace.re = (Fintype.card B : ℝ) * P.trace.re := by
  simp [Matrix.trace_kronecker, Complex.mul_re]

def holderFactor (I B : Type) [Fintype I] [Fintype B] :=
  405 * (Fintype.card I : ℝ)^3 * √(Fintype.card B:ℝ)

theorem defect_holder [Nonempty D] [Nonempty I] {K : I → Matrix B E ℂ} {q : I → ℝ}
    (hk : OrthogonalMap K q) (hq : ∀ i, q i ≤ 1) (Y Z : I → Matrix D F ℂ)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    HS (defect K (stepBlocks Y Z t) - defect K Y) ≤
      holderFactor I B * √(tupleMass Y + tupleMass Z + 1) * √t := by
  classical
  exact Imaginary.dilation_holder hk hq Y Z ht ht'

end StrongAdditivity
