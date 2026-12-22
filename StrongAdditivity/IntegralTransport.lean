import StrongAdditivity.IntegralLogLaws
import StrongAdditivity.UniformTransport

/-! # Uniform frequency transport for continuous near-maximizers -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {o : Ordering u} {c a : ℝ}
    [DecidableEq E] [Nonempty I]
    (h : CycleData u K C a) (ha : a ≤ 1/2) (hm : Maximizing w o c)
    (hc : SingleCycle u.row u.col) {b : ℝ}

include h ha hm hc

theorem Maximizing.transport {L R : w.Operators} (hl : w.LinkActions L R)
    (hb : 0 ≤ b) (q : ℕ) :
    ∀ᶠ j in atTop, ∀ m i t, |t| ≤ b →
      w.transportAt m i j (fun e => L e j) t ≤ w.scale.x j ^ q :=
  uniform_transport hl ⟨hm.logs h ha,hc⟩ hb q

/-- Both orientations of every link, with a common threshold for actions and frequencies. -/
theorem Maximizing.uniform_transport {α : ℕ → Type} {N W : w.ActionField α}
    (hl : w.UniformActions N W) (hb : 0 ≤ b) (q : ℕ) :
    ∀ᶠ j in atTop, ∀ m i (p : α j) t, |t| ≤ b →
      w.transportAt m i j (N j p) t ≤ w.scale.x j ^ q := by
  apply eventually_all.mpr
  intro m
  apply eventually_all.mpr
  intro i
  filter_upwards [hl.transport ⟨hm.logs h ha,hc⟩ m i hb q] with j hj
  exact fun p t ht => (le_abs_self _).trans (hj (p,⟨t,ht⟩))

end StrongAdditivity.IntegralProbe
