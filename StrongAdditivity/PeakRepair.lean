import StrongAdditivity.RepairLift
import StrongAdditivity.PeakTail

/-! # Quantitative repair of a near-optimal tuple -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I D A : Type} [Fintype I] [Fintype A] [DecidableEq A]
    {Y W : I → CMatrix A} {r L δ : ℝ}

omit [DecidableEq A] in
theorem mass_gram (Y : I → CMatrix A) : tupleMass Y = ∑ i, hsSq (Y i) := by
  simp only [tupleMass_eq,HS_sq]

namespace Regulation
variable {u : Regulation I}

theorem penalty_order (u : Regulation I) (N : ℕ) (h : ∀ i, rowG Y i ≤ rowG W i ∧ colG Y i ≤ colG W i) :
    u.penalty N Y ≤ u.penalty N W := by
  have hm (m : Matching I) (X Z : I → CMatrix A) (hp : ∀ i, 0 ≤ X i) (hx : ∀ i, X i ≤ Z i) :
      m.sumPairs (linkPenalty u.p u.q N) X ≤ m.sumPairs (linkPenalty u.p u.q N) Z := by
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
    apply (linkPenalty_order (hp i) (hx i) (hp _) u.p_pos.le u.q_pos.le N).trans
    rw [linkPenalty_comm, linkPenalty_comm _ _ _ (Z i)]
    exact linkPenalty_order (hp _) (hx _) ((hp _).trans (hx _)) u.p_pos.le u.q_pos.le N
  apply add_le_add (hm u.row _ _ (rowG_pos Y) (fun i => (h i).1))
  simp only [side,adjBlocks,Matrix.conjTranspose_conjTranspose]
  exact hm u.col _ _ (colG_pos Y) (fun i => (h i).2)

theorem Tails.repair (h : u.Tails r L Y) (hr : 0 < r) (hL : 0 < L) (hy : GramFloor δ Y)
    (hm : tupleMass Y ≤ 2) (n : ℕ) (hn : 2*u.p^n ≤ 1/2) :
    ∃ W : I → CMatrix A, GramFloor δ W ∧ ComparableGrams u.row.mate u.col.mate (u.p^n) W ∧
      (∀ N, u.penalty N Y ≤ u.penalty N W) ∧
      tupleMass Y ≤ tupleMass W ∧
      tupleMass W ≤ tupleMass Y + (8 * Fintype.card I * L)*r^n ∧
      tupleMass (W-Y) ≤ (8 * Fintype.card I * L)*r^n := by
  have hc (i) : excess (colG Y i) (colG Y (u.col.mate i)) (u.p^n) ≤ L*r^n*2 := by
    apply (h.1 i n).trans
    rw [Matrix.trace_mul_comm]
    exact mul_le_mul_of_nonneg_left ((hsSq_le_mass Y _).trans hm) (by positivity)
  have hx (i) : excess (rowG Y i) (rowG Y (u.row.mate i)) (u.p^n) ≤ L*r^n*2 := by
    have ha := h.2 i n
    simp only [adjBlocks, Matrix.conjTranspose_conjTranspose] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left ((hsSq_le_mass Y _).trans hm) (by positivity))
  obtain ⟨W,hw,ho,h₁,h₂,h₃⟩ := repair_blocks (pow_nonneg u.p_pos.le n) hn
    (by positivity : 0 ≤ L*r^n*2) hy hx hc
  refine ⟨W,hw,ho,fun N => u.penalty_order N h₂,?_,?_,?_⟩
  · rw [mass_gram,mass_gram]
    exact Finset.sum_le_sum fun i _ => trace_mono_re (h₂ i).1
  · rw [mass_gram,mass_gram]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h₃ i)).trans_eq ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  · rw [mass_gram]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h₁ i)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring

end Regulation
end StrongAdditivity
