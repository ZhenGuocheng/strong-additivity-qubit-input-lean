import StrongAdditivity.RepairLift
import StrongAdditivity.RowGain
import QIT.States.TraceNorm.Variational

/-! # Contraction in the sum of trace norms for the two directed links -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq A]
    {Y W Z H : I → CMatrix A} {δ t b : ℝ} {u : Regulation I}

theorem norm_conjugate (U : BasisU A) (X : CMatrix A) :
    traceNorm (outFrame U X) = traceNorm X := by
  trans traceNorm ((U : CMatrix A) * X)
  · apply traceNorm_eq_of_mul_conjTranspose_eq
    rw [outFrame,← Matrix.star_eq_conjTranspose,star_mul,star_star,← mul_assoc,
      mul_assoc _ (star (U : CMatrix A)),Unitary.coe_star_mul_self,mul_one,
      Matrix.star_eq_conjTranspose]
  · apply traceNorm_eq_of_conjTranspose_mul_eq
    rw [← Matrix.star_eq_conjTranspose,star_mul,mul_assoc,← mul_assoc (star (U : CMatrix A)),
      Unitary.coe_star_mul_self,one_mul,Matrix.star_eq_conjTranspose]

def totalNorm (Y : I → CMatrix A) := ∑ i, traceNorm (Y i)

def linearRepair (u : Regulation I) (U : I → BasisU A) (t : ℝ)
    (Z : I → CMatrix A) (i : I) :=
  t • (Z (u.row.mate i) + outFrame (U i) (inFrame (U (u.col.mate i)) (Z (u.col.mate i))))

theorem repair_contraction (u : Regulation I) (U : I → BasisU A) (ht : 0 ≤ t)
    (Z : I → CMatrix A) :
    totalNorm (linearRepair u U t Z) ≤ 2*t * totalNorm Z := by
  have hn (V : BasisU A) (X : CMatrix A) : traceNorm (inFrame V X) = traceNorm X := by
    simpa only [outFrame,Unitary.coe_star,star_star,inFrame] using norm_conjugate (star V) X
  have hs (X : CMatrix A) : traceNorm (t • X) = t * traceNorm X := by
    rw [← Complex.coe_smul]
    exact traceNorm_real_smul_eq ht X
  calc
    _ ≤ ∑ i, t * (traceNorm (Z (u.row.mate i)) + traceNorm (Z (u.col.mate i))) := by
      apply Finset.sum_le_sum
      intro i _
      rw [linearRepair,hs]
      apply mul_le_mul_of_nonneg_left _ ht
      exact (traceNorm_add_le _ _).trans_eq (by rw [norm_conjugate,hn])
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,
        u.row.sum_mate (fun i => traceNorm (Z i)),u.col.sum_mate (fun i => traceNorm (Z i))]
      unfold totalNorm
      ring

theorem fixed_total (u : Regulation I) (U : I → BasisU A) (ht : 0 ≤ t) (ht' : 2*t ≤ 1/2)
    (hf : ∀ i, Z i = H i + linearRepair u U t Z i) :
    totalNorm Z ≤ 2 * totalNorm H := by
  have ha : totalNorm Z ≤ totalNorm H + totalNorm (linearRepair u U t Z) := by
    unfold totalNorm
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    conv_lhs => rw [hf]
    exact traceNorm_add_le _ _
  have hn : 0 ≤ totalNorm Z := Finset.sum_nonneg fun i _ => traceNorm_nonneg _
  linarith [repair_contraction u U ht Z,mul_le_mul_of_nonneg_right ht' hn]

end StrongAdditivity.IntegralProbe
