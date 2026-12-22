import StrongAdditivity.RepairComparison
import StrongAdditivity.IntegralTransport
import StrongAdditivity.UniformResidual

/-! # The original probe and transport conclusions after repair -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {o : Ordering u} {c a : ℝ}
    [DecidableEq E] [Nonempty I] {Y : w.Tuples}
    (h : CycleData u K C a) (ha : a ≤ 1/2) (hr : Repair w o c Y)
include h ha hr

theorem Repair.maximizing : Maximizing w o c := by
  refine ⟨hr.bound,?_⟩
  obtain ⟨d,hg,hd⟩ := hr.adaptive
  have hf := (DecayScale.Moderate.const w.scale
    (1 + u.ε * Fintype.card I * 16 * (64/31))).mul_fast (d.fast_rate.pow (by decide : 0 < 62))
  have hc := (DecayScale.Moderate.const w.scale (chargeBound o C c * 5)).mul_fast hr.close
  apply ((hf.add hc).add (hr.value_change h ha d hd).abs).of_bound
  filter_upwards [hg,hr.small] with j hj hw
  rw [abs_of_nonneg (sub_nonneg.mpr (hr.bound _))]
  have ht := near o h.regular.orthogonal (d.pos j) (d.small j) (Y j)
    (by rw [hr.unit]; norm_num) hj
  have he := split o h.regular.orthogonal (C := C) (c := c) (d.pos j) (w j).Y
  have hp := mul_nonneg u.pos.le (penalty_tail u (w j).Y (d.pos j) (d.small j)).1
  have hv := (abs_le.mp (adjusted_change o c (d.pos j) h.herm
    (Y := Y j) (by rw [hr.unit]; norm_num) hw)).2
  have hg' := neg_le_abs (value (average o h.regular.orthogonal (d.rate j)) (w j).Y -
    value (average o h.regular.orthogonal (d.rate j)) (Y j))
  unfold distance
  linarith only [he,hp,ht,hv,hg']

theorem Repair.probe {N W : w.Operators} (hl : w.LinkActions N W) (i : I) :
    (∀ j, FiniteIntegral (rowSquare (w j).Y (fun l => N l j) i (u.row.mate i)) ∧
      FiniteIntegral (colSquare (w j).Y (fun l => N l j) i (u.col.mate i))) ∧
    (i ∈ o.rows → w.scale.Fast fun j =>
      iterated (rowSquare (w j).Y (fun l => N l j) i (u.row.mate i))) ∧
    (i ∈ o.cols → w.scale.Fast fun j =>
      iterated (colSquare (w j).Y (fun l => N l j) i (u.col.mate i))) :=
  (hr.maximizing h ha).probe h ha hl i

variable {α : ℕ → Type} {N W : w.ActionField α}

theorem Repair.uniform_probe (hl : w.UniformActions N W) (q : ℕ) :
    ∀ᶠ j in atTop, ∀ i (p : α j),
      (i ∈ o.rows → |iterated (rowSquare (w j).Y (N j p) i (u.row.mate i))| ≤ w.scale.x j ^ q) ∧
      (i ∈ o.cols → |iterated (colSquare (w j).Y (N j p) i (u.col.mate i))| ≤ w.scale.x j ^ q) :=
  (hr.maximizing h ha).uniform_probe h ha hl q

theorem Repair.uniform_transport (hc : SingleCycle u.row u.col) (hl : w.UniformActions N W)
    {b : ℝ} (hb : 0 ≤ b) (q : ℕ) :
    ∀ᶠ j in atTop, ∀ m i (p : α j) t, |t| ≤ b →
      w.transportAt m i j (N j p) t ≤ w.scale.x j ^ q :=
  (hr.maximizing h ha).uniform_transport h ha hc hl hb q

end StrongAdditivity.IntegralProbe
