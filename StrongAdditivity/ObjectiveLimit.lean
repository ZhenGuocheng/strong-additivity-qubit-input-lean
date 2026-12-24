import StrongAdditivity.UniformObjective
import StrongAdditivity.ObjectiveDirect

/-! # Convergence of the objective through the uniform continuity proved in Section S4 -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {o : Ordering u}
    {a c : ℝ}
variable {D : ℕ → Type} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
    {Y W : (j : ℕ) → I → CMatrix (D j)}

omit [∀ j, DecidableEq (D j)] in
theorem mass_convergence (hm : Tendsto (fun j => tupleMass (Y j)) atTop (𝓝 1))
    (he : Tendsto (fun j => tupleMass (W j - Y j)) atTop (𝓝 0)) :
    Tendsto (fun j => tupleMass (W j)) atTop (𝓝 1) := by
  have hf {T : Type} [Fintype T] (Z : I → CMatrix T) :
      (blockCost (1 : CMatrix I) Z).re = tupleMass Z := by
    simp [blockCost,Matrix.one_apply,ite_mul,tupleMass,Complex.re_sum]
  have ht := ((((hm.sqrt.const_mul 2).add he.sqrt).const_mul
    (costSize (1 : CMatrix I))).mul he.sqrt)
  rw [Real.sqrt_zero,mul_zero] at ht
  have hh : Tendsto (fun j => tupleMass (W j) - tupleMass (Y j)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero (fun _ => abs_nonneg _) _ ht
    intro j
    have hv := cost_change (isHermitian_one (n := I) (α := ℂ)) (Y j) (W j-Y j)
    rwa [add_sub_cancel,hf,hf] at hv
  simpa only [sub_add_cancel,zero_add] using hh.add hm

theorem objective_convergence [Nonempty I] (o : Ordering u) (h : CycleData u K C a)
    (ha : a ≤ 1/2) (hm : Tendsto (fun j => tupleMass (Y j)) atTop (𝓝 1))
    (he : Tendsto (fun j => tupleMass (W j-Y j)) atTop (𝓝 0))
    (hv : Tendsto (fun j => objective o K C (Y j)) atTop (𝓝 c)) :
    Tendsto (fun j => objective o K C (W j)) atTop (𝓝 c) := by
  have hh : Tendsto (fun j => objective o K C (W j) - objective o K C (Y j)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hclose⟩ := uniform_objective o h ha 2 ε hε
    have hd := he.sqrt
    rw [Real.sqrt_zero] at hd
    filter_upwards [hm.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),
      (mass_convergence hm he).eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),
      hd.eventually (gt_mem_nhds hδ)] with j hy hw hδj
    rw [Real.dist_eq,sub_zero]
    exact hclose (Y j) (W j) (le_of_lt hy) (le_of_lt hw) (le_of_lt hδj)
  simpa only [sub_add_cancel,zero_add] using hh.add hv

end StrongAdditivity.IntegralProbe
