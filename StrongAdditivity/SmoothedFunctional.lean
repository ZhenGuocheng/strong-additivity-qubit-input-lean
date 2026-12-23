import StrongAdditivity.RegularComponent
import StrongAdditivity.ParameterFamilies
import StrongAdditivity.TestFunctional

/-! # The smoothed objective is a positive linear average on the tests -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {I B E A : Type} [Fintype I] [DecidableEq I] [Fintype B] [Fintype E]
    [Fintype A] [DecidableEq A] {u : Regulation I} {a p : ℝ} {S : GainMap I}

def Active (u : Regulation I) (B E : Type) [Fintype B] [Fintype E] (a p : ℝ)
    (S : GainMap I) : Prop := ∃ b, RegularComponent u B E a p S b

omit [Fintype I] in
theorem ordered_functional {P : GainMap I → Prop} {S : Segment → GainMap I}
    (hp : 0 < p) (hp' : p ≤ 1) (hs : Parameters P S) (hh : ∀ x, P (S x)) :
    Functional P (ordered p S) := by
  refine functional_integrate hs hh (density_integrable hp hp') ?_ continuous_clip
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact (density_pos ((cutoff_pos hp).trans hx.1)).le

omit [Fintype I] in
theorem probe_functional {P : GainMap I → Prop} {S : Parameter → GainMap I}
    (hs : CoefficientFamily S) (hh : ∀ x, P (S x)) : Functional P (probeAverage S) :=
  functional_integrate (hs.eval hh) hh probe_integrable
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) continuous_coordinates

variable [DecidableEq B] [DecidableEq E] {K : I → Matrix B E ℂ} {C : CMatrix I}

theorem smoothed_functional (o : Ordering u) (h : CycleData u K C a)
    (ha : a ≤ 1/2) (hp : 0 < p) (hp' : p ≤ 1) (hl : cutoff p ≤ 1/2) :
    Functional (Active u B E a p) (smoothed o h.regular.orthogonal p) := by
  let P := Active u B E a p
  have hr (i : I) (x : Segment) : P (signMap (smoothLevel p) u.row i x) :=
    ⟨_,(sign_regular u B E i h.regular.pos h.small hp hp' hl x).1⟩
  have hc (i : I) (x : Segment) : P (signAdj (smoothLevel p) u.col i x) :=
    ⟨_,(sign_regular u B E i h.regular.pos h.small hp hp' hl x).2⟩
  have hs : Functional P (signAverage u p) := by
    refine Functional.plus (functional_sum Finset.univ
      (fun i => ordered p (signMap (smoothLevel p) u.row i)) ?_)
      (functional_sum Finset.univ (fun i => ordered p (signAdj (smoothLevel p) u.col i)) ?_)
    · exact fun i => ordered_functional hp hp' ((parameter_sign _ _ _).eval (hr i)) (hr i)
    · exact fun i => ordered_functional hp hp'
        ((parameter_sign (smoothLevel p) u.col i).dual (hc i)) (hc i)
  have ht : Functional P (probeSum o) := by
    refine Functional.plus (functional_sum o.rows (fun i => probeAverage (horizontal u i)) ?_)
      (functional_sum o.cols (fun i => probeAverage (vertical u i)) ?_)
    · exact fun i => probe_functional (parameter_row (u.row.ne i).symm)
        (fun z => ⟨_,(both_probes u B E i h.regular.pos ha hp hp' z).1⟩)
    · exact fun i => probe_functional (parameter_col (u.col.ne i).symm)
        (fun z => ⟨_,(both_probes u B E i h.regular.pos ha hp hp' z).2⟩)
  exact Functional.plus (functional_point (P := P)
    (S := GainMap.full K h.regular.orthogonal) ⟨true,full_regular h hp hp'⟩)
    ((hs.plus (ht.times (by norm_num : (0:ℝ) ≤ 4))).times u.pos.le)

end StrongAdditivity.IntegralProbe
