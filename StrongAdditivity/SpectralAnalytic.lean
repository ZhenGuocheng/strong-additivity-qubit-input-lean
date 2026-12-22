import StrongAdditivity.SpectrumLimit

/-! # Holomorphic spectral sums, including at multiple eigenvalues -/

noncomputable section
namespace StrongAdditivity.Reflection
open Polynomial Matrix Filter Topology
open scoped Matrix.Norms.Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem small_remainder {M : ℂ → Matrix ι ι ℂ} {a : ℂ}
    (hM : DifferentiableAt ℂ M a) {r : ℂ → ℂ}
    (hr : ∀ x ∈ spectrum ℂ (M a), ContinuousAt r x)
    (hz : ∀ x ∈ spectrum ℂ (M a), r x = 0) :
    HasDerivAt (fun z => spectralSum (M z) (fun x => (M a).charpoly.eval x * r x))
      0 a := by
  let P := (M a).charpoly
  have hp : spectralSum (M a) (fun x => P.eval x * r x) = 0 := by
    have he := sum_congr (A := M a) (f := fun x => P.eval x * r x)
      (g := fun _ => 0) fun x hx => by simp [hz x hx]
    simpa [spectralSum] using he
  rw [hasDerivAt_iff_tendsto_slope]
  change Tendsto (fun z => (z - a)⁻¹ * (spectralSum (M z) (fun x =>
      P.eval x * r x) - spectralSum (M a) (fun x => P.eval x * r x))) _ _
  simp only [hp,sub_zero,sum_mul]
  have hm := hM.continuousAt.continuousWithinAt (s := {a}ᶜ)
  apply sum_vanish hm
  intro ε hε
  obtain ⟨C,hC,h⟩ := (diff_poly hM P).isBigO_sub.exists_pos
  let D := C * ‖(1 : Matrix ι ι ℂ)‖ + 1
  have hd : 0 < D := by unfold D; positivity
  have he : ∀ᶠ z in 𝓝[≠] a, ∀ x ∈ spectrum ℂ (M z), ‖r x‖ < ε / D := by
    apply eventually_spec hm
    intro x hx
    have ht := (hr x hx).norm.tendsto
    rw [hz x hx,norm_zero] at ht
    exact tendsto_snd.eventually (ht.eventually (gt_mem_nhds (div_pos hε hd)))
  have hb := h.bound
  filter_upwards [he, self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hb] with z hz' hza hb'
  have huv : z ≠ a := hza
  change ‖aeval (M z) P - aeval (M a) (M a).charpoly‖ ≤ C * ‖z - a‖ at hb'
  rw [Matrix.aeval_self_charpoly, sub_zero] at hb'
  intro x hx
  have hs := spectrum.norm_le_norm_mul_of_mem (spec_eval hx P)
  rw [← mul_assoc,norm_mul,norm_mul,norm_inv]
  refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans
    ((le_div_iff₀' hd).mp (hz' x hx).le)
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr huv))]
  exact hs.trans ((mul_le_mul_of_nonneg_right hb' (norm_nonneg _)).trans
    (by unfold D; nlinarith [norm_nonneg (z - a)]))

theorem diff_sum {M : ℂ → Matrix ι ι ℂ} {a : ℂ}
    (hM : DifferentiableAt ℂ M a) {U : Set ℂ} (hu : IsOpen U)
    (hs : spectrum ℂ (M a) ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    DifferentiableAt ℂ (fun z => spectralSum (M z) f) a := by
  obtain ⟨P,g,hg,he⟩ := analytic_remainder (M a) hu hs hf
  obtain ⟨Q,hQ⟩ := interpolate (M a) g
  have h := small_remainder hM (r := fun x => g x - Q.eval x)
    (fun x hx => (hg.continuousOn.continuousAt (hu.mem_nhds (hs hx))).sub Q.continuous.continuousAt)
    (fun x hx => sub_eq_zero.mpr (hQ x hx).symm)
  have ht : f = fun x => (P + (M a).charpoly * Q).eval x +
      (M a).charpoly.eval x * (g x - Q.eval x) := by
    funext x
    rw [he x,eval_add,eval_mul]
    ring
  rw [ht]
  simp only [spectralSum,Multiset.sum_map_add]
  exact (diff_trace hM _).add h.differentiableAt

end StrongAdditivity.Reflection
