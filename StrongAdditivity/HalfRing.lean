import StrongAdditivity.HalfPlaneBarrier

/-! # Comparing boundary values with a normal derivative -/

noncomputable section
namespace StrongAdditivity.Reflection
open Filter Topology Complex

def OnBoundary (h : ℂ → ℝ) :=
  ∀ {S : Set ℂ}, IsCompact S → (∀ z ∈ interior S, 0 < z.im) →
    ∀ {b : ℂ → ℂ}, (∀ z ∈ S, DifferentiableAt ℂ b z) →
    ∀ {p : ℂ}, p ∈ S → ∃ z ∈ S, z ∉ interior S ∧ h p + (b p).re ≤ h z + (b z).re

def LogGrowth (h : ℂ → ℝ) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ w in 𝓝 (0 : ℂ), ∀ z : ℂ, z*w = 1 → 0 ≤ z.im →
    h z ≤ K * (1 + |Real.log ‖z‖|)

def FlatNormal (h : ℂ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[>] (0 : ℝ), -(ε*y) ≤ h (ofReal y * I)

def halfRing (R r : ℝ) (t : ℂ) := Metric.closedBall (0 : ℂ) R ∩
  {z : ℂ | 0 ≤ z.im} ∩ {z : ℂ | r ≤ ‖z-t‖}

theorem ring_compact (R r : ℝ) (t : ℂ) : IsCompact (halfRing R r t) :=
  ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im)).inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)

theorem ring_inside (R r : ℝ) (t : ℂ) (z : ℂ) (hz : z ∈ interior (halfRing R r t)) :
    0 < z.im := by
  have h : ∀ᶠ x in 𝓝 z, x ∈ halfRing R r t := mem_interior_iff_mem_nhds.mp hz
  obtain ⟨a,ha,ha'⟩ := Metric.eventually_nhds_iff.mp h
  have he := @ha' (z - ((a/2 : ℝ) : ℂ)*I) (by
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,norm_I,
      mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith)
  have hh : 0 ≤ (z - ((a/2 : ℝ) : ℂ)*I).im := he.1.2
  simp only [sub_im,mul_im,ofReal_re,ofReal_im,I_re,I_im] at hh
  linarith

theorem ring_edge {R r : ℝ} {t z : ℂ} (hz : z ∈ halfRing R r t)
    (he : z ∉ interior (halfRing R r t)) : ‖z‖ = R ∨ z.im = 0 ∨ ‖z-t‖ = r := by
  by_contra! h
  apply he
  have h1 := Metric.mem_closedBall.mp hz.1.1
  rw [dist_zero_right] at h1
  rw [mem_interior_iff_mem_nhds]
  apply inter_mem
  · apply inter_mem
    · apply Filter.mem_of_superset _ Metric.ball_subset_closedBall
      apply Metric.isOpen_ball.mem_nhds
      rw [Metric.mem_ball,dist_zero_right]
      exact lt_of_le_of_ne h1 h.1
    · exact continuous_im.continuousAt.eventually (lt_mem_nhds
        (lt_of_le_of_ne (show 0 ≤ z.im from hz.1.2) (Ne.symm h.2.1))) |>.mono fun _ ha => le_of_lt ha
  · exact ((continuous_id.sub (continuous_const (y := t))).norm.continuousAt.eventually
      (lt_mem_nhds (lt_of_le_of_ne (show r ≤ ‖z - t‖ from hz.2)
        (Ne.symm h.2.2)))).mono fun _ ha => le_of_lt ha

theorem outer_radius {h : ℂ → ℝ} (hg : LogGrowth h) {d M : ℝ} (hd : 0 < d) (hm : 0 ≤ M)
    (p : ℂ) : ∃ R : ℝ, ‖p‖ ≤ R ∧ ∀ z : ℂ, 0 ≤ z.im → ‖z‖ = R →
      h z + M ≤ d * (shield z).re := by
  obtain ⟨K,hK,h⟩ := hg
  obtain ⟨a,ha,ha'⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨b,hb,hb'⟩ := outer_limit K M hK hm hd
  let R := max ‖p‖ (max b (a⁻¹ + 1))
  have hl : b ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hu : a⁻¹ < R := lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨R,le_max_left _ _,fun z hz he => ?_⟩
  have h0 : z ≠ 0 := norm_pos_iff.mp (by rw [he]; exact hb.trans_le hl)
  have hs : dist z⁻¹ 0 < a := by
    rw [dist_zero_right,norm_inv,he,inv_lt_comm₀ (hb.trans_le hl) ha]
    exact hu
  exact (add_le_add (@ha' z⁻¹ hs z (mul_inv_cancel₀ h0) hz) le_rfl).trans
    (hb' z hz (he.symm ▸ hl))

end StrongAdditivity.Reflection
