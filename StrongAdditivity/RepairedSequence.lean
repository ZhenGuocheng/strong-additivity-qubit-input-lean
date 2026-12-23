import StrongAdditivity.AdmissibleScale
import StrongAdditivity.TotalLift
import StrongAdditivity.InvertibleFloor
import StrongAdditivity.RepairComparison

/-! # Producing the input to the two-copy argument from the continuous maximizers -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
open Set
open scoped Kronecker Matrix.Norms.L2Operator
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {Y : I → CMatrix A} {i : I} {W : CMatrix A}
variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {o : Ordering u}
    {c a b δ R : ℝ}

theorem repair_sample {j n : ℕ} (hn : RepairScale u b j n)
    (h : Attains o K C Y) (hd : CycleData u K C a) (hδ : 0 < δ) (hy : GramFloor δ Y)
    (hb : 0 < b) (hB : Budget o K C a (bestScore o K C) b)
    (ht : bestScore o K C - objective o K C Y < Real.exp (-paramM ((u.p^n)⁻¹)))
    (hg : |bestScore o K C - objective o K C Y| ≤ (u.p^n)^j) :
    ∃ (v : u.Sample K C j) (Z : I → CMatrix v.A), Attains o K C Z ∧
      |bestScore o K C - objective o K C Z| ≤ (u.p^v.n)^j ∧
      √(tupleMass (v.Y-Z)) ≤ (u.p^v.n)^j ∧
      bestScore o K C - objective o K C Z < Real.exp (-paramM ((u.p^v.n)⁻¹)) ∧
      Real.exp (-paramM ((u.p^v.n)⁻¹)) ≤ (u.p^v.n)^j := by
  obtain ⟨hr,hc⟩ := h.tails hd hδ hy hb hB hn.lower
  rw [inv_inv] at hr hc
  have hp := pow_pos u.p_pos n
  obtain ⟨W,hw,hcomp,he,hl,hu⟩ :=
    lift_total u hp.le hn.small (tailCost_pos _ _).le hy hr hc
  have hs : (u.p^n)^j ≤ 1 := pow_le_one₀ hp.le (pow_le_one₀ u.p_pos.le u.small.le)
  have h₁ := (he.trans hn.tail)
  rw [h.unit] at hl hu
  have h₂ := hu.trans (add_le_add le_rfl hn.tail)
  have hv : tupleMass W ≤ 1 + (u.p^n)^j :=
    h₂.trans (add_le_add le_rfl (by rw [sq]; exact mul_le_of_le_one_right (pow_pos hp j).le hs))
  have hm : |tupleMass W - 1| ≤ (u.p^n)^j := by rw [abs_of_nonneg (sub_nonneg.mpr hl)]; linarith
  let v : u.Sample K C j := ⟨n,hn.large,A,W,0,δ,hδ,hw,hcomp,by linarith,by linarith,hm⟩
  exact ⟨v,Y,h,hg,Real.sqrt_le_iff.mpr ⟨(pow_pos hp j).le,h₁⟩,ht,hn.gap⟩

variable [Nonempty I]

theorem samples_from_maxima (o : Ordering u) (hd : CycleData u K C a)
    (ho : SingleCycle u.row u.col) :
    ∃ (w : u.Samples K C) (Y : w.Tuples), (∀ j, Attains o K C (Y j)) ∧
      Repair w o (bestScore o K C) Y := by
  obtain ⟨b,hb,hB⟩ := budget_exists o K C a (bestScore o K C)
  have hs (j : ℕ) : ∃ (v : u.Sample K C j) (Z : I → CMatrix v.A), Attains o K C Z ∧
      |bestScore o K C - objective o K C Z| ≤ (u.p^v.n)^j ∧
      √(tupleMass (v.Y-Z)) ≤ (u.p^v.n)^j ∧
      bestScore o K C - objective o K C Z < Real.exp (-paramM ((u.p^v.n)⁻¹)) ∧
      Real.exp (-paramM ((u.p^v.n)⁻¹)) ≤ (u.p^v.n)^j := by
    obtain ⟨n,hn⟩ := admissible_exists u hb j
    obtain ⟨d,_,Y,h,hi,hg,ht⟩ := approximate_max o hd ho (paramM ((u.p^n)⁻¹))
    obtain ⟨δ,hδ,hy⟩ := floor_exists hi
    exact repair_sample hn h hd hδ hy hb hB ht (by rw [abs_of_nonneg hg]; exact ht.le.trans hn.gap)
  choose w Y h hg he ht hx using hs
  refine ⟨w,Y,h,best_majorant o hd.regular.orthogonal hd.herm,fun j => (h j).unit,
    (fast_power w).of_bound (Eventually.of_forall hg),?_,?_,?_⟩
  · apply (fast_power w).of_bound
    filter_upwards with j
    rw [distance,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact he j
  · intro j
    rw [Real.sqrt_eq_rpow]
    exact ht j
  · apply (fast_power w).of_bound
    filter_upwards with j
    rw [abs_of_pos (Real.exp_pos _),Real.sqrt_eq_rpow]
    exact hx j

end StrongAdditivity.IntegralProbe
