import StrongAdditivity.PathTransport
import StrongAdditivity.SingleCycle
import StrongAdditivity.WeightedCommutation

/-! # Two uses of the closing equation for loops with independent frequencies -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Frequency IntegralProbe Filter
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i k l : I} {τ σ : ℕ → ℝ} {P Q : SeqMat w.Sizes} {m : LinkKind} {a b c : ℝ}
variable [DecidableEq I] [Nonempty I] [DecidableEq E] {o : Ordering u}
variable {n r : ℕ}

theorem FrequencyPath.loopcomm (h : CycleData u K C a) (ha : a ≤ 1/2)
    (hm : Maximizing w o c) (hc : SingleCycle u.row u.col)
    (hp : w.FrequencyPath i i n P) (hq : w.FrequencyPath i i r Q) :
    w.scale.Near (P * Q * rootSeq (w.block i)) (Q * P * rootSeq (w.block i)) := by
  obtain ⟨f,rfl⟩ := hp.transport h ha hm
  obtain ⟨g,rfl⟩ := hq.transport h ha hm
  rw [near_root_iff]
  exact Wire.mutual_iff.mp (f.loop.mutual g.loop (w.single hc i))

omit [DecidableEq I] [Nonempty I] [DecidableEq E] in
theorem FrequencyPath.shifted_inverse (hp : w.FrequencyPath i i n P)
    (ht : BoundedFreq τ) :
    w.FrequencyPath i i n (powers (w.block i) τ * seqAdj P * powers (w.block i) (-τ)) :=
  hp.reverse.shift ht

end StrongAdditivity.Regulation.Samples
