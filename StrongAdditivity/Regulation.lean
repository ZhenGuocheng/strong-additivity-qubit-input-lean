import StrongAdditivity.Matching
import StrongAdditivity.BlockAdjoint
import StrongAdditivity.MixBounds

/-! # The finite-scale regularized variational problem -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder

structure Regulation (I : Type) where
  row : Matching I
  col : Matching I
  p : ℝ
  q : ℝ
  ε : ℝ
  narrow : 2/3 ≤ p
  small : p < 1
  weight : √p < q
  decay : q < 1
  pos : 0 < ε

namespace Regulation

variable {I B E D F : Type} (u : Regulation I)

def swap : Regulation I := { u with row := u.col, col := u.row }

theorem p_pos : 0 < u.p := by linarith [u.narrow]
theorem q_pos : 0 < u.q := (Real.sqrt_pos.mpr u.p_pos).trans u.weight
theorem pq : u.p < u.q := by
  apply lt_of_le_of_lt _ u.weight
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt u.p_pos.le,sq]
  exact mul_le_of_le_one_right u.p_pos.le u.small.le

def penaltyFactor := (1-√u.p/u.q)⁻¹ * 4

theorem penaltyFactor_pos : 0 < u.penaltyFactor := by
  have h := sub_pos.mpr ((div_lt_one u.q_pos).mpr u.weight)
  unfold penaltyFactor
  positivity

variable [Fintype I] [Fintype D] [Fintype F] [DecidableEq D] [DecidableEq F]

def side (m : Matching I) (N : ℕ) (Y : I → Matrix D F ℂ) :=
  m.sumPairs (linkPenalty u.p u.q N) (fun i => Y i * (Y i)ᴴ)

def penalty (N : ℕ) (Y : I → Matrix D F ℂ) :=
  u.side u.row N Y + u.side u.col N (adjBlocks Y)

theorem penalty_adj (N : ℕ) (Y : I → Matrix D F ℂ) :
    u.swap.penalty N (adjBlocks Y) = u.penalty N Y := by
  rw [penalty,adjBlocks_adj,penalty,add_comm]
  rfl

omit [DecidableEq F] in
theorem side_bounds (m : Matching I) (N : ℕ) (Y : I → Matrix D F ℂ) :
    0 ≤ u.side m N Y ∧ u.side m N Y ≤ u.penaltyFactor * tupleMass Y := by
  have hp (i) := (posSemidef_self_mul_conjTranspose (Y i)).nonneg
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ =>
      linkPenalty_nonneg (hp i) (hp (m.mate i)) u.p_pos u.q_pos N) (by norm_num)
  · apply Matching.sumPairs_le m (fun i => (hsInner (Y i) (Y i)).re)
    intro i j
    have h := linkPenalty_le (hp i) (hp j) u.p_pos u.small u.weight N
    rw [penaltyFactor, mul_assoc, hsInner,hsInner,Matrix.trace_mul_comm (Y i)ᴴ,
      Matrix.trace_mul_comm (Y j)ᴴ]
    exact h

theorem penalty_bounds (N : ℕ) (Y : I → Matrix D F ℂ) :
    0 ≤ u.penalty N Y ∧ u.penalty N Y ≤ 2 * u.penaltyFactor * tupleMass Y := by
  obtain ⟨ha,hb⟩ := u.side_bounds u.row N Y
  obtain ⟨hc,hd⟩ := u.side_bounds u.col N (adjBlocks Y)
  rw [tupleMass_adj] at hd
  rw [penalty]
  exact ⟨add_nonneg ha hc,by linarith⟩

omit [DecidableEq F] in
theorem side_mono (m : Matching I) {N M : ℕ} (h : N ≤ M) (Y : I → Matrix D F ℂ) :
    u.side m N Y ≤ u.side m M Y := by
  have hp (i) := (posSemidef_self_mul_conjTranspose (Y i)).nonneg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    linkPenalty_mono (hp i) (hp (m.mate i)) u.p_pos u.q_pos h) (by norm_num)

variable [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

def score (K : I → Matrix B E ℂ) (C : CMatrix I) (N : ℕ) (Y : I → Matrix D F ℂ) :=
  J₀ K C Y + u.ε * u.penalty N Y

def adjusted (K : I → Matrix B E ℂ) (C : CMatrix I) (c : ℝ) (N : ℕ) (Y : I → Matrix D F ℂ) :=
  u.score K C N Y - c*tupleMass Y - (tupleMass Y-1)^2

theorem score_adj (K : I → Matrix B E ℂ) (C : CMatrix I) (N : ℕ) (Y : I → Matrix D F ℂ) :
    u.swap.score (adjBlocks K) Cᵀ N (adjBlocks Y) = u.score K C N Y := by
  rw [score,score,J₀_adj,penalty_adj]
  rfl

theorem adjusted_adj (K : I → Matrix B E ℂ) (C : CMatrix I) (c : ℝ) (N : ℕ)
    (Y : I → Matrix D F ℂ) :
    u.swap.adjusted (adjBlocks K) Cᵀ c N (adjBlocks Y) = u.adjusted K C c N Y := by
  rw [adjusted,adjusted,score_adj,tupleMass_adj]

omit [DecidableEq E] in
theorem score_mono (K : I → Matrix B E ℂ) (C : CMatrix I) {N M : ℕ} (h : N ≤ M)
    (Y : I → Matrix D F ℂ) : u.score K C N Y ≤ u.score K C M Y :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (u.side_mono _ h _) (u.side_mono _ h _)) u.pos.le)

end Regulation
end StrongAdditivity
