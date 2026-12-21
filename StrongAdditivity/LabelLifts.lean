import StrongAdditivity.ComponentData
import StrongAdditivity.ActVelocity

/-! # Lifting row and column actions with uniform bounds -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {a : ℝ} {u : Regulation I} {K : I → Matrix B E ℂ}
    {C : CMatrix I}

open scoped Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A] {N W Y : I → CMatrix A} {r : ℝ}

theorem op_square {L : CMatrix A} (h : ‖L‖ ≤ r) :
    Lᴴ * L ≤ r^2 • (1 : CMatrix A) := by
  apply le_trans _ (smul_le_smul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg L) h 2)
    (zero_le_one : (0 : CMatrix A) ≤ 1))
  simpa only [Matrix.star_eq_conjTranspose, Algebra.algebraMap_eq_smul_one] using
    CStarAlgebra.star_mul_le_algebraMap_norm_sq L

omit [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
theorem RowSupport.lift {m : Matching I} (h : RowSupport m K) (hr : 0 ≤ r)
    (hn : ∀ i, N (m.mate i) = N i) (hb : ∀ i, ‖N i‖ ≤ r) :
    ∃ M : B → CMatrix A, Respects K N M ∧ ∀ b, ‖M b‖ ≤ r := by
  classical
  have H (b : B) : ∃ M : CMatrix A, ‖M‖ ≤ r ∧ ∀ i e, K i b e ≠ 0 → M = N i := by
    by_cases he : ∃ i e, K i b e ≠ 0
    · obtain ⟨i,e,hi⟩ := he
      refine ⟨N i,hb i,?_⟩
      intro j f hj
      rcases h i j b e f hi hj with rfl|rfl
      · rfl
      · exact (hn i).symm
    exact ⟨0,by simpa using hr,fun i e hi => False.elim (he ⟨i,e,hi⟩)⟩
  choose M hm hm' using H
  exact ⟨M,fun i b e => hm' b i e,hm⟩

structure Actions (u : Regulation I) (Y N W : I → CMatrix A) (r : ℝ) : Prop where
  big : 1 ≤ r
  row : ∀ i, N (u.row.mate i) = N i
  col : ∀ i, W (u.col.mate i) = W i
  normN : ∀ i, ‖N i‖ ≤ r
  normW : ∀ i, ‖W i‖ ≤ r
  left : ∀ i, act N Y i * (act N Y i)ᴴ ≤ r^2 • (Y i * (Y i)ᴴ)
  right : ∀ i, (revAct W Y i)ᴴ * revAct W Y i ≤ r^2 • ((Y i)ᴴ * Y i)

namespace Actions
variable (h : Actions u Y N W r)
include h

omit [Fintype I] [DecidableEq I] in
theorem pos : 0 < r := zero_lt_one.trans_le h.big

omit [Fintype I] [DecidableEq I] in
theorem relativeN (i : I) : RelativeGram (Y i) (act N Y i) (r^2) :=
  ⟨h.left i,act_right_gram N Y i (op_square (h.normN i))⟩

omit [Fintype I] [DecidableEq I] in
theorem relativeW (i : I) : RelativeGram (Y i) (revAct W Y i) (r^2) := by
  refine ⟨?_,h.right i⟩
  have he := act_right_gram W (adjBlocks Y) i (op_square (h.normW i))
  rw [← adj_revAct] at he
  simpa only [adjBlocks,conjTranspose_conjTranspose] using he

end Actions
end StrongAdditivity
