import StrongAdditivity.RepairOptimal
import StrongAdditivity.StageSequence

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

include hb in
omit [DecidableEq E] [DecidableEq I] in
theorem repaired : Repair x.samples o c x.initial where
  bound := hb
  unit j := (x j).data.unit
  gap := x.rapid (fun j => (x j).data.gap)
  close := by
    apply x.rapid
    intro j
    rw [distance,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (x j).data.change

include h ha hb

theorem probes (q : ℕ) : ∀ᶠ j in atTop, ∀ i,
    (i ∈ o.rows → |iterated (rowSquare (x j).s.Y (x j).s.N i (u.row.mate i))| ≤ (x j).r^q) ∧
    (i ∈ o.cols → |iterated (colSquare (x j).s.Y (x j).s.N i (u.col.mate i))| ≤ (x j).r^q) := by
  apply eventually_all.mpr
  intro i
  have he := ((x.repaired hb).probe h ha x.actions i).2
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
  have he := ((x.repaired hb).maximizing h ha).transport h ha x.actions ht q
  filter_upwards [x.probes h ha hb q,he] with j hp hj
  refine ⟨fun i hi => (hp i).1 hi,fun i hi => (hp i).2 hi,?_⟩
  intro m i t h'
  rw [← x.flow]
  exact (hj m i t h').trans (pow_le_pow_left₀ (x.samples.scale.pos j).le (x j).bracket.invert q)

end Selection

end StrongAdditivity.IntegralProbe
