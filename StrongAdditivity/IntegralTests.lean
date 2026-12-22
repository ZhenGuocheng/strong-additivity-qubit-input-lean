import StrongAdditivity.IntegralMaximizers
import StrongAdditivity.AverageBounds
import StrongAdditivity.TestControl

/-! # A common bound for the penalties and both families of probes -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {o : Ordering u} {c a : ℝ}

variable [DecidableEq E] (v : w.Probe) (h : CycleData u K C a)

/-- The same nonnegative test is used on the full map, penalties and probes. -/
structure Tests (v : w.Probe) (o : Ordering u) (h : CycleData u K C a) where
  d : w.Cut
  T : (j : ℕ) → Trial I (w j).A
  radius : ∀ j, 0 ≤ (T j).R
  control : ∀ᶠ j in atTop, Controls v a j (T j)
  terms : ∀ᶠ j in atTop, Shares o h.regular.orthogonal (d.rate j) (T j).test
  fast : w.scale.Fast (fun j => u.ε⁻¹ * average o h.regular.orthogonal (d.rate j) (T j).test)

theorem tests_exist [Nonempty I] (ha : a ≤ 1/2) (hm : Maximizing w o c) :
    Nonempty (Tests v o h) := by
  obtain ⟨d,hc,hg⟩ := hm.adaptive v
  obtain ⟨z,hz⟩ := slack_exists v d h.regular.pos h.small hc
  have hs : ∀ᶠ j in atTop, Shares o h.regular.orthogonal (d.rate j) (trial v d j (z j)).test :=
    hz.control.mono fun j hj => shares o h ha ⟨fun ht => hj.nonneg ht⟩ (d.pos j)
  have hf := test_fast v d (truncations h hm d hg) hz.small (hs.mono fun _ hj => hj.positive)
  exact ⟨d,fun j => trial v d j (z j),d.window_pos,hz.control,hs,
    (DecayScale.Moderate.const w.scale u.ε⁻¹).mul_fast hf⟩

variable {v h} (s : Tests v o h)

theorem Tests.low : ∀ᶠ j in atTop, cutoff (s.d.rate j) ≤ 1/2 := by
  exact (s.d.fast_rate.tendsto.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).mono
    fun j hj => (pow_le_of_le_one (s.d.pos j).le (s.d.small j) (by decide : 128 ≠ 0)).trans hj.le

end StrongAdditivity.IntegralProbe
