import StrongAdditivity.CostAverage

/-! # Two orders of averaging the positive outputs of a coupling map -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace MarginalCost
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {I : Type} [Fintype I]

/-- Entropy is estimated by averaging the two sets of outcomes in opposite orders. -/
theorem grid (ω : State ((A × B) × (A × B))) (w : Law I)
    (X : I → I → State ((A × B) × (A × B))) (p : I → I → ℝ)
    (Y : I → State A) (hp : ∀ i j, 0 ≤ p i j)
    (h : ∑ i, w i • ∑ j, w j • (p i j • (X i j).matrix) = ω.matrix)
    (hl : ∀ i, ∑ j, w j • (p i j • (X i j).marginalA.marginalA.matrix) = (Y i).matrix)
    (hr : ∀ j, ∑ i, w i • (p i j • (X i j).marginalB.marginalA.matrix) = (Y j).matrix) :
    EF (groupPairs ω) ≤ 2 * ∑ i, w i * entropy (Y i) := by
  let q : I × I → ℝ := fun x => w x.1 * (w x.2 * p x.1 x.2)
  have hq (x : I × I) : 0 ≤ q x :=
    mul_nonneg (w.nonneg _) (mul_nonneg (w.nonneg _) (hp _ _))
  have he : ∑ x : I × I, q x • (X x.1 x.2).matrix = ω.matrix := by
    rw [Fintype.sum_prod_type]
    simpa only [q,Finset.smul_sum,smul_smul] using h
  apply (convex_group ω (fun x : I × I => X x.1 x.2) q hq he).trans
  simp only [mul_add,Finset.sum_add_distrib]
  rw [two_mul]
  apply add_le_add
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    have hx := concave (Y i) (fun j => (X i j).marginalA.marginalA) (fun j => w j*p i j)
      (fun j => mul_nonneg (w.nonneg _) (hp _ _)) (by simpa only [smul_smul] using hl i)
    simpa only [Finset.mul_sum,q,mul_assoc] using mul_le_mul_of_nonneg_left hx (w.nonneg i)
  · rw [Fintype.sum_prod_type,Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    have hx := concave (Y j) (fun i => (X i j).marginalB.marginalA) (fun i => w i*p i j)
      (fun i => mul_nonneg (w.nonneg _) (hp _ _)) (by simpa only [smul_smul] using hr j)
    apply le_trans _ (mul_le_mul_of_nonneg_left hx (w.nonneg j))
    rw [Finset.mul_sum]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [q]
    ring

end MarginalCost

end StrongAdditivity
