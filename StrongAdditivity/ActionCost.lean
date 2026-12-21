import StrongAdditivity.LabelLifts
import StrongAdditivity.FirstVariation

/-! # Moving label actions across the quadratic cost -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  {u : Regulation I} {Y N W D T Z : I → CMatrix A} {a r c : ℝ} {S : GainMap I}

omit [Fintype I] in
theorem LinkedCost.shifted {C : CMatrix I} (h : LinkedCost u.row u.col C) (k : ℕ) (b : ℝ) :
    LinkedCost u.row u.col (u.shifted C b k) := by
  intro i j hij
  by_cases he : i = j
  · exact ⟨Or.inl he,Or.inl he⟩
  exact h i j (fun hj => hij (by simp [Regulation.shifted,he,hj]))

namespace Actions
variable {C : CMatrix I} (h : Actions u Y N W r)
include h

omit [DecidableEq I] in
theorem cost_N (hc : LinkedCost u.row u.col C) (Z : I → CMatrix A) :
    costPair C Y (act (adjBlocks N) Z) = costPair C (act N Y) Z := by
  rw [costPair_expand,costPair_expand]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases he : C i j = 0
  · simp [he,ip,hsInner]
  have hm : N j = N i := by
    rcases (hc i j he).1 with rfl|rfl
    · rfl
    · exact h.row i
  rw [act,act,adjBlocks,hm,ip_left,Matrix.mul_smul]

omit [DecidableEq I] in
theorem cost_W (hc : LinkedCost u.row u.col C) (Z : I → CMatrix A) :
    costPair C Y (revAct (adjBlocks W) Z) = costPair C (revAct W Y) Z := by
  rw [costPair_expand,costPair_expand]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases he : C i j = 0
  · simp [he,ip,hsInner]
  have hm : W j = W i := by
    rcases (hc i j he).2 with rfl|rfl
    · rfl
    · exact h.col i
  rw [revAct,revAct,adjBlocks,hm,ip_right,Matrix.smul_mul]

omit [DecidableEq I] in
theorem mass_N (Z : I → CMatrix A) : tupleMass (act (adjBlocks N) Z) ≤ r^2 * tupleMass Z := by
  rw [tupleMass_eq,tupleMass_eq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  rw [act]
  refine pow_le_pow_left₀ (HS_nonneg _) ((HS_mul_left _ _).trans ?_) 2
  apply mul_le_mul_of_nonneg_right _ (HS_nonneg _)
  rw [adjBlocks,show ‖(N i)ᴴ‖ = ‖N i‖ from norm_star _]
  exact h.normN i

omit [DecidableEq I] in
theorem mass_W (Z : I → CMatrix A) : tupleMass (revAct (adjBlocks W) Z) ≤ r^2 * tupleMass Z := by
  rw [tupleMass_eq,tupleMass_eq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow,revAct,adjBlocks,conjTranspose_conjTranspose]
  exact pow_le_pow_left₀ (HS_nonneg _) ((HS_mul_right _ _).trans
    (mul_le_mul_of_nonneg_right (h.normW i) (HS_nonneg _))) 2

end Actions
end StrongAdditivity
