import StrongAdditivity.RegularComponent

/-! # Bounds on each positive contribution to the smoothed objective -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {u : Regulation I} {K : I → Matrix B E ℂ}
    {C : CMatrix I} {a p : ℝ} (o : Ordering u) (h : CycleData u K C a) (ha : a ≤ 1/2)

structure RegularPositive (u : Regulation I) (B E : Type) [Fintype B] [Fintype E]
    (a p : ℝ) (f : GainMap I → ℝ) : Prop where
  term : ∀ {S : GainMap I} {b : Bool}, RegularComponent u B E a p S b → 0 ≤ f S

variable {f : GainMap I → ℝ} (hf : RegularPositive u B E a p f)

structure SmoothShares (o : Ordering u) (hk : OrthogonalMap K (fun _ => 1)) (p : ℝ)
    (f : GainMap I → ℝ) : Prop where
  positive : 0 ≤ smoothed o hk p f
  row : ∀ i, ordered p (signMap (smoothLevel p) u.row i) f ≤ u.ε⁻¹ * smoothed o hk p f
  col : ∀ i, ordered p (signAdj (smoothLevel p) u.col i) f ≤ u.ε⁻¹ * smoothed o hk p f
  shear : ∀ i ∈ o.rows, 4 * probeAverage (horizontal u i) f ≤ u.ε⁻¹ * smoothed o hk p f
  root : ∀ i ∈ o.cols, 4 * probeAverage (vertical u i) f ≤ u.ε⁻¹ * smoothed o hk p f

include hf ha

theorem smooth_shares (hp : 0 < p) (hp' : p ≤ 1) (hl : cutoff p ≤ 1/2) : SmoothShares o h.regular.orthogonal p f := by
  have h₀ := hf.term (full_regular h hp hp')
  have hr (i : I) : 0 ≤ ordered p (signMap (smoothLevel p) u.row i) f :=
    ordered_nonneg hp fun t => hf.term (sign_regular u B E i h.regular.pos h.small hp hp' hl t).1
  have hc (i : I) : 0 ≤ ordered p (signAdj (smoothLevel p) u.col i) f :=
    ordered_nonneg hp fun t => hf.term (sign_regular u B E i h.regular.pos h.small hp hp' hl t).2
  have hx (i : I) : 0 ≤ probeAverage (horizontal u i) f :=
    probe_nonneg fun z => hf.term (both_probes u B E i h.regular.pos ha hp hp' z).1
  have hy (i : I) : 0 ≤ probeAverage (vertical u i) f :=
    probe_nonneg fun z => hf.term (both_probes u B E i h.regular.pos ha hp hp' z).2
  have hu := Finset.sum_nonneg (s := Finset.univ) fun i _ => hr i
  have hv := Finset.sum_nonneg (s := Finset.univ) fun i _ => hc i
  have hs := Finset.sum_nonneg (s := o.rows) fun i _ => hx i
  have ht := Finset.sum_nonneg (s := o.cols) fun i _ => hy i
  have hp' : 0 ≤ signAverage u p f := add_nonneg hu hv
  have hq' : 0 ≤ probeSum o f := add_nonneg hs ht
  have he : signAverage u p f + 4 * probeSum o f ≤ u.ε⁻¹ * smoothed o h.regular.orthogonal p f := by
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
