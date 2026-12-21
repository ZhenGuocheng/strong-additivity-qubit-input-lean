import StrongAdditivity.BlockForm
import StrongAdditivity.GramDerivative
import StrongAdditivity.TensorFrame
import StrongAdditivity.RelativeGradient

/-! # The homogeneous functional of an orthogonal family of coefficients -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

def blockGain (K : I → Matrix B E ℂ) (q : I → ℝ) (Y : I → Matrix D F ℂ) :=
  G (combine K Y) - ∑ i, q i * G (Y i)

def defect (K : I → Matrix B E ℂ) (Y : I → Matrix D F ℂ) :=
  gamma (combine K Y) - combine K (fun i => gamma (Y i))

def stepBlocks (Y Z : I → Matrix D F ℂ) (t : ℝ) := Y + t • Z

omit [DecidableEq I] [DecidableEq E] [DecidableEq F] in
theorem defect_center (K : I → Matrix B E ℂ) (Y : I → Matrix D F ℂ)
    {P : CMatrix D} (hp : P.PosDef) :
    defect K Y = centered ((1 : CMatrix B) ⊗ₖ P) (combine K Y) -
      combine K (fun i => centered P (Y i)) := by
  have he : cfc Real.log ((1 : CMatrix B) ⊗ₖ P) * combine K Y =
      combine K (fun i => cfc Real.log P * Y i) := by
    rw [cfc_tensor_one_left B hp.isHermitian, combine_tensor, Matrix.mul_sum, combine_tensor]
    exact Finset.sum_congr rfl fun i _ => by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  unfold defect centered
  rw [he, show (fun i => gamma (Y i) - cfc Real.log P * Y i) =
    (fun i => gamma (Y i)) - (fun i => cfc Real.log P * Y i) from rfl, combine_sub]
  abel

theorem deriv_blockGain {K : I → Matrix B E ℂ} {q : I → ℝ} (hk : OrthogonalMap K q)
    (Y Z : I → Matrix D F ℂ) (t : ℝ) :
    HasDerivAt (fun s => blockGain K q (stepBlocks Y Z s))
      (2 * ip (defect K (stepBlocks Y Z t)) (combine K Z)) t := by
  have h := (deriv_G_line (combine K Y) (combine K Z) t).sub
    (HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i s => q i * G (Y i + s • Z i))
      (A' := fun i => q i * (2 * ip (gamma (Y i + t • Z i) + (Y i + t • Z i)) (Z i)))
      (fun i _ => (deriv_G_line (Y i) (Z i) t).const_mul (q i)))
  have hb (X : I → Matrix D F ℂ) :
      2 * ip (gamma (combine K X) + combine K X) (combine K Z) -
        ∑ i, q i * (2 * ip (gamma (X i) + X i) (Z i)) =
      2 * ip (defect K X) (combine K Z) := by
    have ha (L M N : Matrix D F ℂ) : ip (L+M) N = ip L N + ip M N := by
      rw [ip_comm, ip_add, ip_comm N L, ip_comm N M]
    rw [defect, ip_comm _ (combine K Z), ip_add, ip_comm (combine K Z) (gamma _),
      ip_comm (combine K Z) (combine K X), hk.ip_combine,
      ip_comm (_ - _), ip_sub, ip_comm (combine K Z) (gamma _),
      ip_comm (combine K Z) (combine K _), hk.ip_combine]
    simp_rw [ha, mul_left_comm (q _) (2:ℝ), mul_add, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  rw [← hb]
  simpa only [blockGain, stepBlocks, combine_add, combine_smul, Pi.add_apply, Pi.smul_apply]
    using! h

end StrongAdditivity
