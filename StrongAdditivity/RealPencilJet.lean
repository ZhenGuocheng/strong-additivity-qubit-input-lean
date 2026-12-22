import StrongAdditivity.CenterError
import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Real first-order data for a function holomorphic near the origin -/

noncomputable section
namespace StrongAdditivity.Reflection
open Filter Topology Complex

theorem real_slope {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0)
    (hr : ∀ x : ℝ, (f x).im = 0) : (dslope f 0 0).im = 0 := by
  have h0 : (f 0).im = 0 := by simpa using hr 0
  have hc := continuousAt_dslope_same.mpr hf
  have ht : Tendsto (fun t : ℝ => (dslope f 0 t).im) (𝓝[>] 0) (𝓝 (dslope f 0 0).im) := by
    have he : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [ofReal_zero] using (continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    exact continuous_im.continuousAt.tendsto.comp (hc.tendsto.comp he)
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have h := congrArg Complex.im (sub_smul_dslope f 0 (t : ℂ))
  simp only [sub_zero,smul_eq_mul,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,
    sub_im,hr t,h0] at h
  exact ((mul_eq_zero.mp (by simpa using h)).resolve_left (ne_of_gt ht')).symm

theorem real_jet {f : ℂ → ℂ} (hf : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ f z)
    (hr : ∀ x : ℝ, (f x).im = 0) :
    ∃ a b C : ℝ, 0 ≤ C ∧ ∀ᶠ w in 𝓝 (0 : ℂ),
      ‖f w - ((a : ℂ) + w * b)‖ ≤ C * logError w := by
  let g := dslope f 0
  have hg : DifferentiableAt ℂ g 0 := by
    obtain ⟨s,hs,ho,h0⟩ := mem_nhds_iff.mp hf
    have hd : DifferentiableOn ℂ f s := fun z hz =>
      (show DifferentiableAt ℂ f z from hs hz).differentiableWithinAt
    exact ((Complex.differentiableOn_dslope (ho.mem_nhds h0)).mpr hd).differentiableAt (ho.mem_nhds h0)
  have he : ((f 0).re : ℂ) = f 0 := Complex.ext rfl (by simpa using (hr 0).symm)
  have ht : ((g 0).re : ℂ) = g 0 := Complex.ext rfl (real_slope hf.self_of_nhds hr).symm
  obtain ⟨C,hc,h⟩ := hg.isBigO_sub.exists_pos
  refine ⟨(f 0).re,(g 0).re,C,hc.le,?_⟩
  filter_upwards [h.bound] with w hw
  rw [he,ht,show f w - (f 0 + w * g 0) = w * (g w - g 0) by
    have hu := sub_smul_dslope f 0 w
    rw [sub_zero,smul_eq_mul] at hu
    unfold g
    linear_combination -hu,norm_mul]
  rw [sub_zero] at hw
  exact (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans
    ((show ‖w‖ * (C * ‖w‖) = C * ‖w‖^2 by ring).le.trans
      (mul_le_mul_of_nonneg_left (logError_ge w) hc.le))

end StrongAdditivity.Reflection
