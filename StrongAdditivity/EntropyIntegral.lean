import StrongAdditivity.EntropyPrimitives

/-! # The integral formula for x log x on the closed half-line -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {x : ℝ}

theorem integralA (hx : 0 < x) : IntegrableOn (kernelA x) (Ioi 0) ∧
    (∫ t in Ioi 0, kernelA x t) = phi x := by
  have hc : ContinuousWithinAt (primitiveA x) (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    unfold primitiveA
    fun_prop (disch := positivity)
  have hd : ∀ t ∈ Ioi 0, HasDerivAt (primitiveA x) (kernelA x t) t :=
    fun _ ht => derivativeA hx ht
  have hi : IntegrableOn (kernelA x) (Ioi 0) := by
    rcases le_total x 1 with he|he
    · apply integrableOn_Ioi_deriv_of_nonpos hc hd _ (primitiveA_limit x)
      intro t ht
      have ht' : 0 < t := ht
      exact sub_nonpos.mpr (div_le_div_of_nonneg_left hx.le (by positivity) (by linarith))
    · apply integrableOn_Ioi_deriv_of_nonneg hc hd _ (primitiveA_limit x)
      intro t ht
      have ht' : 0 < t := ht
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left hx.le (by positivity) (by linarith))
  refine ⟨hi,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi (primitiveA_limit x)]
  simp [primitiveA,phi]

theorem integralB (hx : 0 < x) : IntegrableOn (kernelB x) (Ioi 0) ∧
    (∫ t in Ioi 0, kernelB x t) = -x := by
  have hc : ContinuousWithinAt (primitiveB x) (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    have hh : ContinuousAt (fun t : ℝ => t * Real.log (t+x)) 0 := by
      fun_prop (disch := positivity)
    exact Real.continuous_mul_log.continuousAt.sub hh
  have hd : ∀ t ∈ Ioi 0, HasDerivAt (primitiveB x) (kernelB x t) t :=
    fun _ ht => derivativeB hx ht
  have hi := integrableOn_Ioi_deriv_of_nonpos hc hd
    (fun _ ht => sub_nonpos.mpr (ratio_lower hx.le ht)) (primitiveB_limit hx.le)
  refine ⟨hi,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi (primitiveB_limit hx.le)]
  simp [primitiveB]

def logKernel (x t : ℝ) := x/(1+t) - Real.log (1+x/t)

/-- The scalar integral (xlogx), including the singular endpoint x = 0. -/
theorem xlogx (hx : 0 ≤ x) : IntegrableOn (logKernel x) (Ioi 0) ∧
    phi x = x + ∫ t in Ioi 0, logKernel x t := by
  rcases hx.eq_or_lt with h|h
  · subst x
    rw [show logKernel 0 = fun _ => 0 by funext t; simp [logKernel]]
    exact ⟨integrableOn_zero,by simp⟩
  have he : logKernel x =ᵐ[volume.restrict (Ioi 0)] kernelA x + kernelB x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    simp only [Pi.add_apply,kernelA,kernelB,logKernel,ratioLog,add_div,div_self ht'.ne',
      add_comm t 1]
    ring
  obtain ⟨ha,h₁⟩ := integralA h
  obtain ⟨hb,h₂⟩ := integralB h
  refine ⟨(ha.add hb).congr he.symm,?_⟩
  rw [integral_congr_ae he]
  simp only [Pi.add_apply]
  rw [integral_add ha hb,h₁,h₂]
  ring

end Six

end StrongAdditivity
