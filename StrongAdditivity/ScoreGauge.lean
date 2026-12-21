import StrongAdditivity.LabelIsometry
import StrongAdditivity.ActionCost

/-! # Exact invariance of the regulated score under matched changes of basis -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {I A : Type} [Fintype A] [DecidableEq A] {u : Regulation I}
    {N W : I → CMatrix A}

structure Gauge (u : Regulation I) (N W : I → CMatrix A) : Prop where
  row : ∀ i, N (u.row.mate i) = N i
  col : ∀ i, W (u.col.mate i) = W i
  left : ∀ i, (N i)ᴴ * N i = 1
  right : ∀ i, (W i)ᴴ * W i = 1

def changeBlocks (N W Y : I → CMatrix A) (i : I) := N i * Y i * (W i)ᴴ

namespace Gauge
variable (h : Gauge u N W) (Y : I → CMatrix A)
include h

theorem inner (i j : I) (hn : N j = N i) (hw : W j = W i) :
    hsInner (changeBlocks N W Y i) (changeBlocks N W Y j) = hsInner (Y i) (Y j) := by
  rw [changeBlocks,changeBlocks,hn,hw]
  exact hsInner_isometries _ _ ⟨_,h.left i⟩ ⟨_,h.right i⟩

variable [Fintype I] {C : CMatrix I}

theorem mass : tupleMass (changeBlocks N W Y) = tupleMass Y := by
  rw [tupleMass,tupleMass]
  exact Finset.sum_congr rfl fun i _ => congrArg Complex.re (h.inner Y i i rfl rfl)

theorem cost (hc : LinkedCost u.row u.col C) :
    blockCost C (changeBlocks N W Y) = blockCost C Y := by
  rw [blockCost,blockCost]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases he : C i j = 0
  · rw [he,zero_mul,zero_mul]
  have hn : N j = N i := by
    rcases (hc i j he).1 with rfl|rfl
    · rfl
    · exact h.row i
  have hw : W j = W i := by
    rcases (hc i j he).2 with rfl|rfl
    · rfl
    · exact h.col i
  rw [h.inner Y i j hn hw]

variable [DecidableEq I]

theorem gain (S : GainMap I) (hr : RowSupport u.row S.K)
    (hc : RowSupport u.col (adjBlocks S.K)) :
    S.value (changeBlocks N W Y) = S.value Y := by
  have he : changeBlocks N W Y = act N (revAct W Y) := by
    funext i
    exact Matrix.mul_assoc _ _ _
  have hg (i : I) : G (changeBlocks N W Y i) = G (Y i) :=
    G_isometries _ ⟨_,h.left i⟩ ⟨_,h.right i⟩
  rw [GainMap.value,GainMap.value,blockGain,blockGain]
  simp_rw [hg]
  rw [he,hr.G_action h.row h.left,G_rev_action hc h.col h.right]

theorem score {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {K : I → Matrix B E ℂ} {a : ℝ} (ha : CycleData u K C a) (k : ℕ) :
    u.score K C k (changeBlocks N W Y) = u.score K C k Y := by
  have ht := ha.regular.orthogonal
  have he := u.split_score ht C 0 k (changeBlocks N W Y)
  have hg := u.split_score ht C 0 k Y
  rw [zero_mul,sub_zero,h.cost Y (ha.linked.shifted k 0)] at he
  rw [zero_mul,sub_zero] at hg
  rw [he,hg,Regulation.sumGain,Regulation.sumGain]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h.gain Y _ (ha.component l).1 (ha.component l).2.1]

end Gauge
end StrongAdditivity
