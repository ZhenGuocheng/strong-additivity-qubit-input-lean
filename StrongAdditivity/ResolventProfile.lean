import StrongAdditivity.TrialWeights
import StrongAdditivity.TrialComplement

/-! # Spectral expression for the Schur trace -/

noncomputable section
namespace StrongAdditivity.Shear
open QIT Matrix
open MeasureTheory Filter Topology Set
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A] {Z X Y : CMatrix A}
    {d : A → ℝ} {x y s t r b h z : ℝ}

theorem resolvent_entry (d : A → ℝ) (Z : CMatrix A) (b : ℝ) (hz : 0 < z) (i j : A) :
    Complex.normSq (resolvent d Z b z i j) =
      z / (((d i)^2+z)*(b^2*(d j)^2+z)) * Complex.normSq (Z i j) := by
  have hp : 0 < (d i)^2+z := by positivity
  have hq : 0 < b^2*(d j)^2+z := by positivity
  simp only [resolvent,invRoot,realDiag,one_pow,one_mul,Matrix.smul_apply,
    Complex.real_smul,Matrix.mul_diagonal,Matrix.diagonal_mul,map_mul,Complex.normSq_ofReal,
    ← sq (√z),← sq (√((d i)^2+z))⁻¹,← sq (√(b^2*(d j)^2+z))⁻¹,
    inv_pow,Real.sq_sqrt hz.le,Real.sq_sqrt hp.le,Real.sq_sqrt hq.le]
  rw [div_eq_mul_inv,mul_inv]
  ring

theorem profile_eq (d : A → ℝ) (Z : CMatrix A) (b : ℝ) (hz : 0 < z) :
    profile d Z b z = hsSq Z / (1+z) - hsSq (resolvent d Z b z) := by
  rw [profile,hsSq_sum,hsSq_sum,Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integrand,resolvent_entry d Z b hz i j,sub_mul,one_div,mul_comm (1+z)⁻¹,
    div_eq_mul_inv _ (1+z)]

end StrongAdditivity.Shear
