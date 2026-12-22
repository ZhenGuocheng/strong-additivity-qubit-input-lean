import StrongAdditivity.ObjectiveModulus
import StrongAdditivity.ObjectiveDirect

/-! # Dimension independent continuity along convergent sequences of tuples -/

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
    have ht := (changeTail_limit u).eventually (gt_mem_nhds (half_pos hε))
    have hp : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < p := self_mem_nhdsWithin
    obtain ⟨p,hp',h₁,hl⟩ := (hp.and ((eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds zero_lt_one)).and ht)).exists
    have hx := he.sqrt.const_mul (changeConstant o h.regular.orthogonal C p)
    rw [Real.sqrt_zero,mul_zero] at hx
    filter_upwards [hm.eventually (lt_mem_nhds zero_lt_one),
      hm.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),he.eventually (gt_mem_nhds zero_lt_one),
      (mass_convergence hm he).eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),
      hx.eventually (gt_mem_nhds (half_pos hε))] with j hy hb hd hw hq
    rw [Real.dist_eq,sub_zero]
    apply (change_estimate o h ha hp' (le_of_lt h₁) hy (le_of_lt hb) (le_of_lt hw)
      (le_of_lt hd)).trans_lt
    exact (add_lt_add hq hl).trans_eq (add_halves ε)
  simpa only [sub_add_cancel,zero_add] using hh.add hv

end StrongAdditivity.IntegralProbe
