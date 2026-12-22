import StrongAdditivity.IntegralResidual
import StrongAdditivity.UniformActions

/-! # One threshold for all links and all actions in Lemma S4 -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {o : Ordering u} {c a : ℝ} {α : ℕ → Type} {N W : w.ActionField α}

omit [DecidableEq I] in
theorem uniform_of_actions (hl : w.UniformActions N W)
    (f : (j : ℕ) → (I → CMatrix (w.Sizes j)) → ℝ)
    (hf : ∀ L R, w.LinkActions L R → w.scale.Fast (fun j => f j (fun i => L i j))) :
    Rapid w.scale (fun j (p : α j) => f j (N j p)) := by
  apply rapid_of_choices
  intro g
  apply (hf _ _ (hl.choose g)).mono
  refine Eventually.of_forall fun j => ?_
  simp only [chooseAction]
  cases g j with
  | none => simp
  | some p => exact le_rfl

variable [DecidableEq E] [Nonempty I]
    (h : CycleData u K C a) (ha : a ≤ 1/2) (hm : Maximizing w o c)
include h ha hm

theorem Maximizing.uniform_probe (hl : w.UniformActions N W) (q : ℕ) :
    ∀ᶠ j in atTop, ∀ i (p : α j),
      (i ∈ o.rows → |iterated (rowSquare (w j).Y (N j p) i (u.row.mate i))| ≤ w.scale.x j ^ q) ∧
      (i ∈ o.cols → |iterated (colSquare (w j).Y (N j p) i (u.col.mate i))| ≤ w.scale.x j ^ q) := by
  apply eventually_all.mpr
  intro i
  have hr : ∀ᶠ j in atTop, ∀ p : α j, i ∈ o.rows →
      |iterated (rowSquare (w j).Y (N j p) i (u.row.mate i))| ≤ w.scale.x j ^ q := by
    by_cases hi : i ∈ o.rows
    · exact (uniform_of_actions hl (fun j L => iterated (rowSquare (w j).Y L i (u.row.mate i)))
        (fun _ _ he => (hm.probe h ha he i).2.1 hi) q).mono fun _ hj p _ => hj p
    exact Eventually.of_forall fun _ _ hi' => (hi hi').elim
  have hc : ∀ᶠ j in atTop, ∀ p : α j, i ∈ o.cols →
      |iterated (colSquare (w j).Y (N j p) i (u.col.mate i))| ≤ w.scale.x j ^ q := by
    by_cases hi : i ∈ o.cols
    · exact (uniform_of_actions hl (fun j L => iterated (colSquare (w j).Y L i (u.col.mate i)))
        (fun _ _ he => (hm.probe h ha he i).2.2 hi) q).mono fun _ hj p _ => hj p
    exact Eventually.of_forall fun _ _ hi' => (hi hi').elim
  exact (hr.and hc).mono fun _ hj p => ⟨hj.1 p,hj.2 p⟩

end StrongAdditivity.IntegralProbe
