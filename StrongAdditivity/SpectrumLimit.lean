import StrongAdditivity.SpectrumControl
import StrongAdditivity.PencilInterpolation

/-! # Continuity of sums over an unordered spectrum -/

noncomputable section
namespace StrongAdditivity.Reflection
open Polynomial Matrix Filter Topology
open scoped Matrix.Norms.Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem interpolate (A : Matrix ι ι ℂ) (f : ℂ → ℂ) :
    ∃ P : ℂ[X], ∀ x ∈ spectrum ℂ A, P.eval x = f x := by
  classical
  let s := (spec_finite A).toFinset
  exact ⟨Lagrange.interpolate s id f, fun x hx =>
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (show x ∈ s by simpa [s] using hx)⟩

theorem sum_vanish {α : Type} {l : Filter α} {M : α → Matrix ι ι ℂ}
    {A : Matrix ι ι ℂ} (_hM : Tendsto M l (𝓝 A)) {f : α → ℂ → ℂ}
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in l, ∀ x ∈ spectrum ℂ (M k), ‖f k x‖ ≤ ε) :
    Tendsto (fun k => spectralSum (M k) (f k)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let n : ℝ := Fintype.card ι
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hδ : 0 < ε / (n + 1) := by positivity
  filter_upwards [hf _ hδ] with k hk
  rw [dist_zero_right]
  apply (sum_norm hk).trans_lt
  change n * _ < _
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  nlinarith

theorem sum_limit {α : Type} {l : Filter α} {M : α → Matrix ι ι ℂ}
    {A : Matrix ι ι ℂ} (hM : Tendsto M l (𝓝 A)) {f : α → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ x ∈ spectrum ℂ A, Tendsto (fun u : α × ℂ => f u.1 u.2)
      (l ×ˢ 𝓝 x) (𝓝 (g x))) :
    Tendsto (fun k => spectralSum (M k) (f k)) l (𝓝 (spectralSum A g)) := by
  obtain ⟨P,hP⟩ := interpolate A g
  have hc : Continuous (fun A : Matrix ι ι ℂ => spectralSum A P.eval) := by
    simp only [trace_poly]
    apply Continuous.matrix_trace
    clear hP
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | monomial n a =>
      simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X]
      exact continuous_const.mul (continuous_id.pow n)
  have hz : Tendsto (fun k => spectralSum (M k) (fun x => f k x - P.eval x)) l (𝓝 0) := by
    apply sum_vanish hM
    intro ε hε
    apply eventually_spec hM
    intro x hx
    have hp := (P.continuous.continuousAt (x := x)).tendsto.comp
      (show Tendsto (fun a : α × ℂ => a.2) (l ×ˢ 𝓝 x) (𝓝 x) from tendsto_snd)
    have ht := (hf x hx).sub hp
    rw [hP x hx, sub_self] at ht
    exact (Metric.tendsto_nhds.mp ht ε hε).mono fun _ h => by
      rw [dist_zero_right] at h
      exact h.le
  have hr := hz.add (hc.continuousAt.tendsto.comp hM)
  simp only [Function.comp_def,← sum_sub,sub_add_cancel,zero_add] at hr
  rw [← sum_congr hP]
  exact hr

end StrongAdditivity.Reflection
