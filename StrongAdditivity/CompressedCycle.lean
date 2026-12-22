import StrongAdditivity.PartitionOrder
import StrongAdditivity.LogPartition

/-! # The logarithmic partition associated with the common tree frame -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Frequency IntegralProbe Filter
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i k l : I} {τ σ : ℕ → ℝ} {P Q : SeqMat w.Sizes} {m : LinkKind} {a b c : ℝ}
variable {v d e f g : I} {n : ℕ}
variable [DecidableEq I] [Nonempty I] [DecidableEq E] {o : Ordering u}

namespace TreeFrame
variable (T : w.TreeFrame v)

theorem compressed (h : CycleData u K C a) (ha : a ≤ 1/2)
    (hm : Maximizing w o c) (hc : SingleCycle u.row u.col) :
    ∃ t : ℕ → ℝ, (∀ j, t j ∈ Set.Ico 0 1) ∧
      LogPartition w.scale (T.partition t) T.H v T.U := by
  obtain ⟨t,ht,hp⟩ := T.translation h ha hm hc
  refine ⟨t,ht,T.U_unit,fun _ _ => Real.exp_pos _,?_,T.H_bound,T.partition_fixed t,
    T.partition_lo t,T.partition_hi t,T.compare_root,fun i => hp (.inl i),
    ?_,?_,fun i => (T.globalcomm h ha hm hc i i BoundedFreq.zero).1,T.tracecomm h ha hm hc⟩
  · apply DecayScale.Moderate.of_bound (T.H_bound v)
    exact Eventually.of_forall fun j =>
      (abs_of_nonneg (HS_nonneg _)).trans_le (T.partition_mass t j)
  · have he := hp (.inr false)
    rw [tests,SeqPinch.left_fixed (T.partition_fixed t)] at he
    exact he
  · have he := hp (.inr true)
    rw [tests,SeqPinch.right_fixed (T.partition_fixed t)] at he
    exact he

end TreeFrame

end StrongAdditivity.Regulation.Samples
