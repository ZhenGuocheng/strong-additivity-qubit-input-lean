import StrongAdditivity.FourierTransfer
import StrongAdditivity.LinkTailCost
import StrongAdditivity.CutoffOrder
import StrongAdditivity.UniformTransport

/-! # Frequency transport from the integrated tests, with uniformity in the actions -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples DecayScale Set
open scoped Matrix.Norms.L2Operator
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Nonempty I]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {o : Ordering u} {c a : ℝ} {N W : w.Operators} {i k : I} {m : LinkKind}
    {b : Bool} {d : ℕ}
variable {R : ℝ} {τ : ℕ → ℝ}

theorem Maximizing.fourier_transport (h : CycleData u K C a) (ha : a ≤ 1/2)
    (hm : Maximizing w o c) (hl : w.LinkActions N W)
    (m : LinkKind) (i : I) (ht : ∀ j, |τ j| ≤ R) :
    w.scale.Fast (w.transportError N m i τ) := by
  have hr : 0 ≤ R := (abs_nonneg _).trans (ht 0)
  obtain ⟨A,hA,hmul⟩ := uniform_transform hr
  obtain ⟨H,_,hweight⟩ := weight_bound hr
  let k := neighbor u m i
  refine remove_windows (g := fun d j => windowInt (width w.scale d j) (errorSeq w N m k i j))
    (K := H) hA (moderate_tail hl i k) (fun _ hd => smallcomm h ha hm hl m i hd) ?_
  intro d j hd
  rw [abs_of_nonneg (show 0 ≤ w.transportError N m i τ j from HS_nonneg _)]
  apply (mul_le_mul_of_nonneg_right (hmul _ (ht j) m)
    (show 0 ≤ w.transportError N m i τ j from HS_nonneg _)).trans
  rw [transport_eq]
  exact transfer_bound (w.block_unit k j) (w.block_unit i j) (w.scale.pos j)
    (sample_compare_rev w m i j) (sample_compare w m i j) hd (N k j) (N i j)
    (hweight _ hd _ (ht j) m)

theorem Maximizing.fourier_uniform (h : CycleData u K C a) (ha : a ≤ 1/2)
    (hm : Maximizing w o c) {α : ℕ → Type} {L U : w.ActionField α}
    (hl : w.UniformActions L U) (hr : 0 ≤ R) (q : ℕ) :
    ∀ᶠ j in atTop, ∀ m i (p : α j) t, |t| ≤ R →
      w.transportAt m i j (L j p) t ≤ w.scale.x j ^ q := by
  apply eventually_all.mpr
  intro m
  apply eventually_all.mpr
  intro i
  have he : Rapid (α := fun j => α j × {t : ℝ // |t| ≤ R}) w.scale
      (fun j p => w.transportAt m i j (L j p.1) p.2.val) := by
    apply rapid_of_choices
    intro g
    let v : (j : ℕ) → Option (α j) := fun j => (g j).map Prod.fst
    let σ : ℕ → ℝ := fun j => (g j).elim 0 fun p => p.2.val
    have ht : ∀ j, |σ j| ≤ R := by
      intro j
      unfold σ
      cases g j with
      | none => simpa using hr
      | some p => exact p.2.property
    convert hm.fourier_transport h ha (hl.choose v) m i ht using 1
    funext j
    simp only [transportError,chooseAction,v,σ,propagator_eq]
    cases g j with
    | none => simp
    | some p => rfl
  filter_upwards [he q] with j hj
  exact fun p t ht => (le_abs_self _).trans (hj (p,⟨t,ht⟩))

end StrongAdditivity.IntegralProbe
