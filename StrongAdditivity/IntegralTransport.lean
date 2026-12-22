import StrongAdditivity.FourierTransport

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
    {b : ℝ}

include h ha hm

theorem Maximizing.transport {L R : w.Operators} (hl : w.LinkActions L R)
    (hb : 0 ≤ b) (q : ℕ) :
    ∀ᶠ j in atTop, ∀ m i t, |t| ≤ b →
      w.transportAt m i j (fun e => L e j) t ≤ w.scale.x j ^ q := by
  have h₁ : w.UniformActions (α := fun _ => Unit)
      (fun j _ i => L i j) (fun j _ i => R i j) := by
    refine ⟨fun j _ i => congrFun (hl.row i) j,fun j _ i => congrFun (hl.col i) j,?_,?_,?_,?_⟩
    · intro i
      obtain ⟨k,hk⟩ := hl.left i
      exact ⟨k,hk.mono fun j hj _ => hj⟩
    · intro i
      obtain ⟨k,hk⟩ := hl.right i
      exact ⟨k,hk.mono fun j hj _ => hj⟩
    · intro i
      obtain ⟨k,hk⟩ := hl.relative i
      exact ⟨k,hk.mono fun j hj _ => hj⟩
    · exact fun i k => (hl.agree i k).mono fun j hj _ => hj
  filter_upwards [hm.fourier_uniform h ha h₁ hb q] with j hj
  exact fun m i t ht => hj m i () t ht

/-- Both orientations of every link, with a common threshold for actions and frequencies. -/
theorem Maximizing.uniform_transport {α : ℕ → Type} {N W : w.ActionField α}
    (hl : w.UniformActions N W) (hb : 0 ≤ b) (q : ℕ) :
    ∀ᶠ j in atTop, ∀ m i (p : α j) t, |t| ≤ b →
      w.transportAt m i j (N j p) t ≤ w.scale.x j ^ q :=
  hm.fourier_uniform h ha hl hb q

end StrongAdditivity.IntegralProbe
