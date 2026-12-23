import StrongAdditivity.RepairOptimal
import StrongAdditivity.StageSequence
import StrongAdditivity.TailScales

/-! # Simultaneous probe bounds on arbitrary sequences of finite stages -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
open scoped Matrix.Norms.L2Operator
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {o : Ordering u}
    {c a r δ b : ℝ} {d q j : ℕ}
    [DecidableEq E] [Nonempty I] (h : CycleData u K C a) (ha : a ≤ 1/2)
    (hb : Majorant o K C c)

namespace Selection
variable (x : Selection o K C c d)

theorem floor_fast (s : DecayScale) : s.Fast (floorError s) := by
  intro n
  have hq := s.limit.const_mul (((2*(n+1)).factorial : ℝ))
  rw [mul_zero] at hq
  filter_upwards [hq.eventually (gt_mem_nhds zero_lt_one)] with j hj
  have hp := exp_vs_power zero_lt_one 2 (by decide) (n+1) (inv_pos.mpr (s.pos j))
  norm_num only [neg_one_mul,Nat.cast_ofNat,← Real.sqrt_eq_rpow,inv_inv,one_pow,div_one] at hp
  rw [pow_succ' (s.x j),← mul_assoc] at hp
  rw [floorError,abs_of_pos (Real.exp_pos _)]
  exact hp.trans (mul_le_of_le_one_left (pow_nonneg (s.pos j).le _) hj.le)

include h ha hb

/-- The input tolerance in the finite estimates need only decay faster than
powers. It enters the cutoff if it exceeds the exponential error. -/
theorem repaired : Maximizing x.samples o c := by
  refine maximizing_of_rapid h ha hb (Y := x.initial) (fun j => (x j).data.unit)
    (x.rapid (fun j => (x j).data.gap)) ?_ (floor_fast _)
  apply x.rapid
  intro j
  rw [distance,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (x j).data.change

theorem probes (q : ℕ) : ∀ᶠ j in atTop, ∀ i,
    (i ∈ o.rows → |iterated (rowSquare (x j).s.Y (x j).s.N i (u.row.mate i))| ≤ (x j).r^q) ∧
    (i ∈ o.cols → |iterated (colSquare (x j).s.Y (x j).s.N i (u.col.mate i))| ≤ (x j).r^q) := by
  apply eventually_all.mpr
  intro i
  have he := ((x.repaired h ha hb).probe h ha x.actions i).2
  have ht (j) : x.samples.scale.x j ^ q ≤ (x j).r^q :=
    pow_le_pow_left₀ (x.samples.scale.pos j).le (x j).bracket.invert q
  apply Eventually.and
  · by_cases hi : i ∈ o.rows
    · exact (he.1 hi q).mono fun j hj _ => hj.trans (ht j)
    exact Eventually.of_forall fun _ hi' => (hi hi').elim
  · by_cases hi : i ∈ o.cols
    · exact (he.2 hi q).mono fun j hj _ => hj.trans (ht j)
    exact Eventually.of_forall fun _ hi' => (hi hi').elim

theorem estimates (ht : 0 ≤ b) (q : ℕ) :
    ∀ᶠ j in atTop, (x j).s.Conclusions o b ((x j).r^q) := by
  have he := (x.repaired h ha hb).transport h ha x.actions ht q
  filter_upwards [x.probes h ha hb q,he] with j hp hj
  refine ⟨fun i hi => (hp i).1 hi,fun i hi => (hp i).2 hi,?_⟩
  intro m i t h'
  rw [← x.flow]
  exact (hj m i t h').trans (pow_le_pow_left₀ (x.samples.scale.pos j).le (x j).bracket.invert q)

end Selection

end StrongAdditivity.IntegralProbe
