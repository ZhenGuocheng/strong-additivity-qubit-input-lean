import StrongAdditivity.IntegralScore
import StrongAdditivity.PenaltyLower

/-! # Positive terms in the truncated variational objective -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {u : Regulation I} {K : I → Matrix B E ℂ}
    {C : CMatrix I} {a p : ℝ} (o : Ordering u) (h : CycleData u K C a) (ha : a ≤ 1/2)

structure Positive (u : Regulation I) (B E : Type) [Fintype B] [Fintype E]
    (a : ℝ) (f : GainMap I → ℝ) : Prop where
  term : ∀ {S : GainMap I} {b : Bool}, Admissible u B E a S b → 0 ≤ f S

variable {f : GainMap I → ℝ} (hf : Positive u B E a f)

structure Shares (o : Ordering u) (hk : OrthogonalMap K (fun _ => 1)) (p : ℝ)
    (f : GainMap I → ℝ) : Prop where
  positive : 0 ≤ average o hk p f
  row : ∀ i, ordered p (penaltyMap u.row i) f ≤ u.ε⁻¹ * average o hk p f
  col : ∀ i, ordered p (penaltyAdj u.col i) f ≤ u.ε⁻¹ * average o hk p f
  shear : ∀ i ∈ o.rows, 4 * probeAverage (horizontal u i) f ≤ u.ε⁻¹ * average o hk p f
  root : ∀ i ∈ o.cols, 4 * probeAverage (vertical u i) f ≤ u.ε⁻¹ * average o hk p f

include hf ha

theorem shares (hp : 0 < p) : Shares o h.regular.orthogonal p f := by
  have h₀ := hf.term (full h)
  have hr (i : I) : 0 ≤ ordered p (penaltyMap u.row i) f :=
    ordered_nonneg hp fun t => hf.term (pair u B E i h.regular.pos h.small
      t.property.1 t.property.2).1
  have hc (i : I) : 0 ≤ ordered p (penaltyAdj u.col i) f :=
    ordered_nonneg hp fun t => hf.term (pair u B E i h.regular.pos h.small
      t.property.1 t.property.2).2
  have hx (i : I) : 0 ≤ probeAverage (horizontal u i) f :=
    probe_nonneg fun z => hf.term (row_ok u B E i h.regular.pos ha z)
  have hy (i : I) : 0 ≤ probeAverage (vertical u i) f :=
    probe_nonneg fun z => hf.term (col_ok u B E i h.regular.pos ha z)
  have hu := Finset.sum_nonneg (s := Finset.univ) fun i _ => hr i
  have hv := Finset.sum_nonneg (s := Finset.univ) fun i _ => hc i
  have hs := Finset.sum_nonneg (s := o.rows) fun i _ => hx i
  have ht := Finset.sum_nonneg (s := o.cols) fun i _ => hy i
  have hp' : 0 ≤ penaltyAverage u p f := add_nonneg hu hv
  have hq' : 0 ≤ probeSum o f := add_nonneg hs ht
  have he : penaltyAverage u p f + 4 * probeSum o f ≤ u.ε⁻¹ * average o h.regular.orthogonal p f := by
    rw [← div_eq_inv_mul,le_div_iff₀' u.pos]
    exact le_add_of_nonneg_left h₀
  have hm := (le_add_of_nonneg_right (mul_nonneg (by norm_num) hq')).trans he
  have hn := (le_add_of_nonneg_left hp').trans he
  refine ⟨add_nonneg h₀ (mul_nonneg u.pos.le (by positivity)),?_,?_,?_,?_⟩
  · intro i
    exact (Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_right hv).trans hm)
  · intro i
    exact (Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_left hu).trans hm)
  · intro i hi
    exact (mul_le_mul_of_nonneg_left ((Finset.single_le_sum (fun j _ => hx j) hi).trans
      (le_add_of_nonneg_right ht)) (by norm_num : (0:ℝ) ≤ 4)).trans hn
  · intro i hi
    exact (mul_le_mul_of_nonneg_left ((Finset.single_le_sum (fun j _ => hy j) hi).trans
      (le_add_of_nonneg_left hs)) (by norm_num : (0:ℝ) ≤ 4)).trans hn

end StrongAdditivity.IntegralProbe
