import StrongAdditivity.HalfRing

/-! # Equality from a one-sided normal estimate on the real boundary -/

noncomputable section
namespace StrongAdditivity.Reflection
open Filter Topology Complex

variable {h : ℂ → ℝ}

theorem spike_comparison (hb : OnBoundary h) (hg : LogGrowth h)
    (hr : ∀ t : ℝ, h t ≤ 0) {t c r : ℝ} (hc : 0 < c) (ha : 0 < r)
    (ht : ∀ z : ℂ, ‖z - t‖ = r → h z + c/r ≤ 0)
    {p : ℂ} (hp : 0 ≤ p.im) (hp' : r ≤ ‖p - t‖) :
    h p + (spike t c p).re ≤ 0 := by
  have hw (d : ℝ) (hd : 0 < d) :
      h p + (spike t c p).re ≤ d * (shield p).re := by
    obtain ⟨R,hR,hu⟩ := outer_radius hg hd (div_pos hc ha).le p
    let b := fun z : ℂ => spike t c z - (d : ℂ) * shield z
    have hm : p ∈ halfRing R r t := ⟨⟨by rwa [Metric.mem_closedBall,dist_zero_right],hp⟩,hp'⟩
    have hd' : ∀ z ∈ halfRing R r t, DifferentiableAt ℂ b z := by
      intro z hz
      have hn : z - t ≠ 0 := norm_pos_iff.mp (ha.trans_le hz.2)
      have hf : DifferentiableAt ℂ (fun x : ℂ => x - t) z := by fun_prop
      have hs : DifferentiableAt ℂ (spike t c) z :=
        (differentiableAt_const ((c : ℂ) * I)).div hf hn
      exact hs.sub ((differentiableAt_const (d : ℂ)).mul (diff_shield (z := z) hz.1.2))
    obtain ⟨z,hz,he,hle⟩ := hb (ring_compact ..) (ring_inside R r t) hd' hm
    simp only [b,sub_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at hle
    have hq : 0 ≤ d * (shield z).re := mul_nonneg hd.le
      ((sq_nonneg _).trans (shield_bound z))
    have hs := spike_le (t := (t : ℂ)) (z := z) hc ha hz.2
    rcases ring_edge hz he with h1|h1|h1
    · linarith [hu z hz.1.2 h1]
    · have hx : (z.re : ℂ) = z := Complex.ext rfl h1.symm
      have hz' := hr z.re
      rw [hx] at hz'
      rw [spike_re t c z,h1,mul_zero,zero_div] at hle
      linarith
    · linarith [ht z h1]
  have hl : Tendsto (fun d : ℝ => d * (shield p).re) (𝓝[>] 0) (𝓝 0) := by
    have ha : Continuous (fun d : ℝ => d * (shield p).re) := by fun_prop
    simpa using (ha.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  exact ge_of_tendsto hl (Filter.Eventually.mono (show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin) hw)

theorem half_plane_equality (hc : Continuous h) (hb : OnBoundary h) (hg : LogGrowth h)
    (hr : ∀ t : ℝ, h t ≤ 0) (hf : FlatNormal h) (h0 : h 0 = 0) (t : ℝ) : h t = 0 := by
  by_contra hn
  have ht := lt_of_le_of_ne (hr t) hn
  let m := -h t / 2
  have hm : 0 < m := by unfold m; linarith
  have ht' : h t < -m := by unfold m; linarith
  obtain ⟨a,ha,ha'⟩ := Metric.eventually_nhds_iff.mp (hc.continuousAt.eventually (gt_mem_nhds ht'))
  have ht0 : (t : ℂ) ≠ 0 := by intro h; rw [h,h0] at hn; contradiction
  let r := min a ‖(t : ℂ)‖ / 2
  have hrt : r < ‖(t : ℂ)‖ := by
    unfold r; linarith [min_le_right a ‖(t : ℂ)‖,norm_pos_iff.mpr ht0]
  have hra : r < a := by unfold r; linarith [min_le_left a ‖(t : ℂ)‖]
  have hrr : 0 < r := by unfold r; exact half_pos (lt_min ha (norm_pos_iff.mpr ht0))
  let c := m*r
  have hcp : 0 < c := mul_pos hm hrr
  have hs (z : ℂ) (hz : ‖z-t‖ = r) : h z + c/r ≤ 0 := by
    have h1 := @ha' z (by rw [dist_eq_norm,hz];exact hra)
    rw [show c/r = m by unfold c; field_simp]
    linarith
  let f := fun y : ℝ => ‖(y : ℂ)*I - t‖
  have hfc : Continuous f := by unfold f; fun_prop
  have hfr : r < f 0 := by simpa [f] using hrt
  let k := f 0 ^ 2 + 1
  have hk : 0 < k := by unfold k; positivity
  have hh : f 0 ^ 2 < k := lt_add_one _
  obtain ⟨y,hy,h1,h2,h3⟩ := ((show ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y from self_mem_nhdsWithin).and
    ((hf (c / k) (div_pos hcp hk)).and
      (((hfc.tendsto 0).eventually (lt_mem_nhds hfr)).filter_mono nhdsWithin_le_nhds |>.and
        ((((hfc.pow 2).tendsto 0).eventually (gt_mem_nhds hh)).filter_mono nhdsWithin_le_nhds)))).exists
  have he := spike_comparison hb hg hr hcp hrr hs (p := (y : ℂ)*I)
    (by simpa using hy.le) h2.le
  rw [spike_re,show ((y : ℂ)*I).im = y by simp] at he
  have h4 : c / k * y < c*y / (f y)^2 := by
    rw [div_mul_eq_mul_div]
    exact div_lt_div_of_pos_left (mul_pos hcp hy)
      (sq_pos_of_pos (hrr.trans h2)) h3
  unfold f at h4
  linarith

end StrongAdditivity.Reflection
