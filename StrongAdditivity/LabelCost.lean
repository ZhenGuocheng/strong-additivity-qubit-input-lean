import StrongAdditivity.CoefficientLog
import StrongAdditivity.LabelGram
import StrongAdditivity.CostBudget

/-! # Size of the coefficient logarithm acting on a block tuple -/

noncomputable section
namespace StrongAdditivity.RelativeLog
open QIT Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {I B E A : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
    {K : I → Matrix B E ℂ} {N Y Z : I → CMatrix A} {M : B → CMatrix A} {x a : ℝ}

omit [DecidableEq B] [DecidableEq E] [DecidableEq A] in
theorem tensor_HS (L : Matrix B E ℂ) (T : CMatrix A) :
    HS (L ⊗ₖ T) = HS L * HS T := by
  rw [HS_sqrt,HS_sqrt,HS_sqrt,← Real.sqrt_mul (hsSq_nonneg _)]
  congr 1
  simp only [hsSq_sum,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,map_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul,Finset.sum_comm (f := fun (x : A) (e : E) =>
    ∑ y, Complex.normSq (L b e) * Complex.normSq (T x y))]
  simp only [Finset.mul_sum]

omit [DecidableEq I] [DecidableEq B] [DecidableEq E] [DecidableEq A] in
theorem combine_bound {r : ℝ} (hr : 0 ≤ r) (hk : ∀ i, HS (K i) ≤ r)
    (Z : I → CMatrix A) :
    HS (combine K Z) ≤ (Fintype.card I:ℝ) * r * √(tupleMass Z) := by
  rw [combine_tensor]
  apply (HS_sum _).trans
  have he (i : I) : HS (K i ⊗ₖ Z i) ≤ r * √(tupleMass Z) := by
    rw [tensor_HS]
    exact mul_le_mul (hk i) (HS_le_mass Z i) (HS_nonneg _) hr
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => he i

def sizeCost (n d : ℝ) := n * √(d * (8*(1+n^2)))

omit [DecidableEq I] [DecidableEq E] in
theorem cost_labels (hk : ∀ i, hsSq (K i) ≤ 1) (Z : I → CMatrix A) :
    HS ((cfc Real.log (total K + patch (total K)) ⊗ₖ (1 : CMatrix A)) * combine K Z) ≤
      sizeCost (Fintype.card I) (Fintype.card B) * √(tupleMass Z) := by
  let L := cfc Real.log (total K + patch (total K))
  have hf := nonneg_iff_posSemidef.mp (total_nonneg K)
  have he : (L ⊗ₖ (1 : CMatrix A)) * combine K Z = combine (fun i => L * K i) Z := by
    simp only [combine_tensor,Matrix.mul_sum,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rw [he]
  exact combine_bound (by positivity) (fun i => log_coeff hf (total_trace hk) (total_le K i)) Z

end StrongAdditivity.RelativeLog
