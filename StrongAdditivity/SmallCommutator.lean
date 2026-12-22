import StrongAdditivity.MixingPoint
import StrongAdditivity.ChosenProbes

/-! # The integral estimate for the derivative commutator in either direction -/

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

omit [DecidableEq E] [DecidableEq I] [Nonempty I] in
theorem local_moderate (hl : w.LinkActions N W) (i k : I) (d : ℕ) :
    w.scale.Moderate (fun j => localCost (N i j) (N k j) (w.block k j)
      (Real.exp (width w.scale d j)*(w.scale.x j)⁻¹)) := by
  have he := (width_exp_moderate w.scale d).mul (Moderate.inv_scale w.scale)
  have ht := ((Moderate.const w.scale 2).mul he).pow 2
  exact ((((Moderate.add (hl.left i) (hl.left k)).mul (w.block_hs k)).mul
    ((Moderate.const w.scale 40).mul ht)).mul (Moderate.const w.scale 4))

theorem picked_comm (h : CycleData u K C a) (ha : a ≤ 1/2) (hm : Maximizing w o c)
    (hl : w.LinkActions N W) (hi : picked o m i) (hd : 0 < d) (b : Bool) :
    let k := neighbor u m i
    w.scale.Fast (fun j => windowInt (width w.scale d j)
      (errorSeq w N m (atLabel i k b) (atLabel i k (!b)) j)) := by
  let k := neighbor u m i
  let F := errorSeq w N m (atLabel i k b) (atLabel i k (!b))
  let D := width w.scale d
  have he := width_exp_moderate w.scale d
  obtain ⟨hf,hs⟩ := probe_integrals h ha hm hl hi
  have hh := fast_average (f := fun j c => F j (signedShift b c))
    (width_pos w.scale hd) (width_moderate w.scale d)
    ((Moderate.const w.scale 16).mul (he.mul (Moderate.inv_scale w.scale)))
    (local_moderate hl (atLabel i k b) (atLabel i k (!b)) d)
    ((Moderate.const w.scale 4).mul (he.pow 2))
    (fun j => (derivative_error_cont _ _ _ _ _).comp
      (show Continuous (signedShift b) by cases b; exact continuous_id; exact continuous_id.neg))
    (fun _ _ => HS_nonneg _) hf (fun _ => raw_pos _ _ _ _ _) hs
  have hm' : w.scale.Fast (fun j => windowInt (D j) (fun c => F j (signedShift b c))) := by
    apply hh
    intro j δ hδ hδ' ht c' hc r hr
    have hn : m = .row → N k j = N i j := by
      intro h
      subst m
      exact congrFun (hl.row i) j
    have hr' : m = .row → w.scale.x j • rowG (w j).Y k ≤ rowG (w j).Y i := by
      intro h
      subst m
      exact (w j).compare.1 i
    exact averaged_point (N := fun l => N l j) (fun l => w.block_unit l j)
      hn (w.scale.pos j) (w.scale.small j) hr' hδ hδ' ht hc hr b
  apply hm'.mono
  filter_upwards [width_pos w.scale hd] with j hj
  rw [window_orient hj.le]

theorem smallcomm (h : CycleData u K C a) (ha : a ≤ 1/2) (hm : Maximizing w o c)
    (hl : w.LinkActions N W) (m : LinkKind) (i : I) (hd : 0 < d) :
    w.scale.Fast (fun j => windowInt (width w.scale d j)
      (errorSeq w N m (neighbor u m i) i j)) := by
  rcases picked_or o m i with hi|hi
  · exact picked_comm h ha hm hl hi hd true
  · have he := picked_comm h ha hm hl hi hd false
    simpa only [atLabel,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,reverse_neighbor]
      using he

end StrongAdditivity.IntegralProbe
