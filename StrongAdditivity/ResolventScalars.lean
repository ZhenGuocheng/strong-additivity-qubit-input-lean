import StrongAdditivity.EntropyIntegral
import StrongAdditivity.LogarithmicMean

/-! # Resolvent integrals for the logarithm and its divided differences -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {a b : ℝ}

def reduced (a t : ℝ) := (t+a)⁻¹ - (t+1)⁻¹

theorem reduced_integral (ha : 0 < a) :
    IntegrableOn (reduced a) (Ioi 0) ∧ (∫ t in Ioi 0, reduced a t) = -Real.log a := by
  have he : reduced a = fun t => -a⁻¹ * kernelA a t := by
    funext t
    rw [reduced,kernelA,div_eq_mul_inv,div_eq_mul_inv,← mul_sub,← mul_assoc,
      neg_mul,inv_mul_cancel₀ ha.ne']
    ring
  rw [he]
  obtain ⟨hi,hh⟩ := integralA ha
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,hh,phi,← mul_assoc,neg_mul,inv_mul_cancel₀ ha.ne',neg_one_mul]

def resProduct (a b t : ℝ) := (t+a)⁻¹ * (t+b)⁻¹

theorem single_integral (ha : 0 < a) :
    IntegrableOn (resProduct a a) (Ioi 0) ∧
    (∫ t in Ioi 0, resProduct a a t) = a⁻¹ := by
  let f := fun t : ℝ => -(t+a)⁻¹
  have hc : ContinuousWithinAt f (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    unfold f
    fun_prop (disch := positivity)
  have hd : ∀ t ∈ Ioi 0, HasDerivAt f (resProduct a a t) t := by
    intro t ht
    have hp : 0 < t+a := add_pos ht ha
    have h := ((hasDerivAt_id' t).add_const a).inv hp.ne'
    convert h.neg using 1
    rw [resProduct]
    field_simp
  have hh : Tendsto f atTop (𝓝 0) := by
    have he : Tendsto (fun t : ℝ => t+a) atTop atTop := tendsto_atTop_add_const_right _ a tendsto_id
    simpa using! he.inv_tendsto_atTop.neg
  have hi := integrableOn_Ioi_deriv_of_nonneg hc hd
    (fun t _ => by rw [resProduct,← sq]; positivity) hh
  exact ⟨hi,by rw [integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi hh]; simp [f]⟩

theorem product_integral (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (resProduct a b) (Ioi 0) ∧
    (∫ t in Ioi 0, resProduct a b t) = dslope Real.log a b := by
  by_cases he : b = a
  · subst b
    rw [dslope_same,(Real.hasDerivAt_log ha.ne').deriv]
    exact single_integral ha
  have heq : resProduct a b =ᵐ[volume.restrict (Ioi 0)]
      (fun t => (reduced a t - reduced b t) / (b-a)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 < t+a := add_pos ht ha
    have hq : 0 < t+b := add_pos ht hb
    rw [resProduct,reduced,reduced,sub_sub_sub_cancel_right]
    field_simp [sub_ne_zero.mpr he]
    ring
  obtain ⟨ha₁,ha₂⟩ := reduced_integral ha
  obtain ⟨hb₁,hb₂⟩ := reduced_integral hb
  refine ⟨((ha₁.sub hb₁).div_const _).congr heq.symm,?_⟩
  rw [integral_congr_ae heq,integral_div,integral_sub ha₁ hb₁,ha₂,hb₂,dslope_of_ne _ he,
    slope_def_field]
  ring

end Six

end StrongAdditivity
