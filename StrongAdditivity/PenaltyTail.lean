import StrongAdditivity.Regulation

/-! # A dimension independent error for shortening the penalty sum -/

noncomputable section
namespace StrongAdditivity.Regulation
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {I D F B E : Type} (u : Regulation I) [Fintype I] [Fintype D] [Fintype F]
    [DecidableEq D] [DecidableEq F] [Fintype B] [DecidableEq B] [Fintype E]

def ratio : ℝ := √u.p / u.q

omit [Fintype I] in
theorem ratio_pos : 0 < u.ratio := div_pos (Real.sqrt_pos.mpr u.p_pos) u.q_pos

omit [Fintype I] in
theorem ratio_small : u.ratio < 1 := (div_lt_one u.q_pos).mpr u.weight

omit [Fintype I] in
theorem link_tail {X Y : CMatrix D} (hx : 0 ≤ X) (hy : 0 ≤ Y) (k N : ℕ) :
    linkPenalty u.p u.q N X Y - linkPenalty u.p u.q k X Y ≤
      (u.ratio^k * u.penaltyFactor) * (X.trace.re + Y.trace.re) := by
  have px : 0 ≤ X.trace.re := (nonneg_iff_posSemidef.mp hx).trace_nonneg.1
  have py : 0 ≤ Y.trace.re := (nonneg_iff_posSemidef.mp hy).trace_nonneg.1
  apply (sub_le_sub
    (linkPenalty_mono hx hy u.p_pos u.q_pos (Nat.le_add_left N k)) le_rfl).trans
  rw [linkPenalty, linkPenalty, Finset.sum_range_add, add_sub_cancel_left, penaltyFactor, ← mul_assoc (u.ratio^k) _ 4]
  have h := mul_le_mul_of_nonneg_left (geom_bound u.ratio_pos.le u.ratio_small N)
    (pow_nonneg u.ratio_pos.le k)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 4)) (add_nonneg px py))
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have ha := pow_le_one₀ u.p_pos.le u.small.le (n := k+j)
  have hb := pow_pos u.p_pos (k+j)
  have hh := add_le_add (mixGain_le hx hy hb ha) (mixGain_le hy hx hb ha)
  apply (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (pow_nonneg u.q_pos.le (k+j)))).trans_eq
  have hs : √(u.p^(k+j)) = (√u.p)^(k+j) := by
    apply (Real.sqrt_eq_iff_mul_self_eq hb.le (pow_nonneg (Real.sqrt_nonneg _) _)).mpr
    rw [← mul_pow,Real.mul_self_sqrt u.p_pos.le]
  rw [hs,← pow_add,ratio,div_pow,div_eq_mul_inv]
  ring

omit [DecidableEq F] in
theorem side_tail (m : Matching I) (k N : ℕ) (Y : I → Matrix D F ℂ) :
    u.side m N Y - u.side m k Y ≤ u.ratio^k * u.penaltyFactor * tupleMass Y := by
  let f (X Z : CMatrix D) := linkPenalty u.p u.q N X Z - linkPenalty u.p u.q k X Z
  let X := fun i => Y i * (Y i)ᴴ
  have hp (i) := (posSemidef_self_mul_conjTranspose (Y i)).nonneg
  have h := Matching.sumPairs_le m (F := f) (X := X) (fun i => (X i).trace.re)
    (fun i j => u.link_tail (hp i) (hp j) k N)
  simp only [f,X,Matching.sumPairs,Matching.total, Finset.sum_sub_distrib,sub_div] at h
  simpa only [side,Matching.sumPairs,Matching.total,tupleMass,hsInner, Matrix.trace_mul_comm (Y _)ᴴ]
    using h

theorem penalty_tail (k N : ℕ) (Y : I → Matrix D F ℂ) :
    u.penalty N Y - u.penalty k Y ≤ 2 * (u.ratio^k * u.penaltyFactor) * tupleMass Y := by
  have h := u.side_tail u.col k N (adjBlocks Y)
  rw [tupleMass_adj] at h
  rw [penalty,penalty]
  linarith only [h,u.side_tail u.row k N Y]

theorem score_tail (K : I → Matrix B E ℂ) (C : CMatrix I) (k N : ℕ) (Y : I → Matrix D F ℂ)
    (hm : tupleMass Y ≤ 2) :
    u.score K C N Y - u.score K C k Y ≤ (4 * u.ε * u.penaltyFactor) * u.ratio^k := by
  have h := mul_le_mul_of_nonneg_left hm
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (mul_nonneg (pow_nonneg u.ratio_pos.le k) u.penaltyFactor_pos.le))
  rw [score,score]
  linarith only [mul_le_mul_of_nonneg_left ((u.penalty_tail k N Y).trans h) u.pos.le]

end StrongAdditivity.Regulation
