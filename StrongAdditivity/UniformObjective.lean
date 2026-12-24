import StrongAdditivity.SignedModulus
import StrongAdditivity.ContinuousScaleLaw

/-! # Uniform continuity in arbitrary block sizes -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {u : Regulation I} (o : Ordering u)
    {K : I → Matrix B E ℂ} {C : CMatrix I} {a p : ℝ} (h : CycleData u K C a)
    {A : Type} [Fintype A] [DecidableEq A]
    {Y W : I → CMatrix A}

variable [Nonempty I]
include h

/-- A single distance threshold works for all finite block sizes on an arbitrary
fixed ball. The radius is given by an upper bound on the squared norm. -/
theorem uniform_objective (ha : a ≤ 1/2) (R : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {D : Type} [Fintype D] [DecidableEq D] (Y W : I → CMatrix D),
      tupleMass Y ≤ R → tupleMass W ≤ R → √(tupleMass (W-Y)) ≤ δ →
        |objective o K C W - objective o K C Y| < ε := by
  let t := (√(|R| + 1))⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hb : t^2 * R ≤ 2 := by
    unfold t
    rw [inv_pow,Real.sq_sqrt (by positivity),inv_mul_le_iff₀ (by positivity)]
    linarith [le_abs_self R,abs_nonneg R]
  have hc : Tendsto (fun p : ℝ => modulusFactor o B C * p^118) (𝓝[>] 0) (𝓝 0) := by
    have hn : ContinuousAt (fun p : ℝ => modulusFactor o B C * p^118) 0 := by fun_prop
    simpa using hn.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  have hex : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < p ∧ p < 1 ∧ modulusFactor o B C * p^118 < t^2 * ε := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hc.eventually (gt_mem_nhds (mul_pos (sq_pos_of_pos ht) hε))] with p h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨p,hp,hp',he⟩ := hex.exists
  have hpos : 0 < p := hp
  refine ⟨cutoff p / t,div_pos (cutoff_pos hpos) ht,?_⟩
  intro D inst de Y W hy hw hd
  have hY : tupleMass (t • Y) ≤ 2 := (tupleMass_scale Y t).trans_le
    ((mul_le_mul_of_nonneg_left hy (sq_nonneg t)).trans hb)
  have hW : tupleMass (t • W) ≤ 2 := (tupleMass_scale W t).trans_le
    ((mul_le_mul_of_nonneg_left hw (sq_nonneg t)).trans hb)
  have hD : √(tupleMass (t • W - t • Y)) ≤ cutoff p := by
    rw [← smul_sub,tupleMass_scale,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.le,mul_comm]
    exact (le_div_iff₀ ht).mp hd
  have hm := objective_modulus o h ha hpos (le_of_lt hp') hY hW hD
  rw [objective_scale W t o h.regular.orthogonal h.herm,
    objective_scale Y t o h.regular.orthogonal h.herm,← mul_sub,abs_mul,abs_of_pos (sq_pos_of_pos ht)] at hm
  exact lt_of_mul_lt_mul_left (hm.trans_lt he) (sq_nonneg t)

end StrongAdditivity.IntegralProbe
