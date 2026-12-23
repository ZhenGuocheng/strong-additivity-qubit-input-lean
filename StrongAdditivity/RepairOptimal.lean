import StrongAdditivity.RepairComparison
import StrongAdditivity.RepairGap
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

include hr in
omit [DecidableEq I] [DecidableEq E] in
/-- Equation (chooseell) for the actual sequence and any compatible direction. -/
theorem Repair.paper_level (v : w.Probe) :
    ∃ d : Level w.scale, CutData v Y o c d ∧
      ∀ᶠ j in atTop, cutoff (d.rate j) = jointError v Y j := by
  obtain ⟨d,hd⟩ := choose_level v Y hr.unit hr.gap hr.close hr.tolerance
  exact ⟨d,hd,hd.exact v Y hr.initial⟩

include h ha in
theorem maximizing_of_rapid (hb : Majorant o K C c) (hu : ∀ j, tupleMass (Y j) = 1)
    (hg : w.scale.Fast (fun j => c - objective o K C (Y j)))
    (hc : w.scale.Fast (distance w Y)) (ht : w.scale.Fast (floorError w.scale)) :
    Maximizing w o c := by
  refine ⟨hb,?_,Y,hu,hg,hc,ht⟩
  let e := fun j => max (floorError w.scale j + distance w Y j) (c - objective o K C (Y j))
  have hl (j) : floorError w.scale j ≤ e j :=
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (le_max_left _ _)
  have hf : w.scale.Fast e := by
    intro n
    filter_upwards [(ht.add hc) n,hg n] with j h₁ h₂
    rw [abs_of_nonneg ((Real.exp_pos _).le.trans (hl j))]
    exact max_le ((le_abs_self _).trans h₁) ((le_abs_self _).trans h₂)
  obtain ⟨d,hd,_⟩ := real_level e hf hl
  apply ((DecayScale.Moderate.const w.scale |expense o B C c|).mul_fast
    (d.fast_rate.pow (by decide : 0 < 112))).of_bound
  filter_upwards [hd] with j hj
  rw [abs_of_nonneg (sub_nonneg.mpr (hb _))]
  have hm := (smooth_change (C := C) (c := c) (w j).Y o h.regular.orthogonal
    (d.pos j) (d.small j)).1
  apply (sub_nonneg.mp hm).trans
  apply gap_after_repair o h ha (d.pos j) (d.small j) (hu j)
  · exact (le_add_of_nonneg_left (Real.exp_pos _).le).trans
      ((le_max_left _ _).trans_eq hj.symm)
  exact (le_max_right _ _).trans_eq hj.symm

include h ha hr

theorem Repair.maximizing : Maximizing w o c :=
  maximizing_of_rapid h ha hr.bound hr.unit hr.gap hr.close hr.tolerance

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

theorem Repair.uniform_transport (hl : w.UniformActions N W)
    {b : ℝ} (hb : 0 ≤ b) (q : ℕ) :
    ∀ᶠ j in atTop, ∀ m i (p : α j) t, |t| ≤ b →
      w.transportAt m i j (N j p) t ≤ w.scale.x j ^ q :=
  (hr.maximizing h ha).uniform_transport h ha hl hb q

end StrongAdditivity.IntegralProbe
