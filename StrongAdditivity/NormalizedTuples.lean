import StrongAdditivity.PositiveTuples

/-! # Density of unit tuples with every block nonzero -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {D F : Type} [Fintype D] [Fintype F]

theorem positive_approximation {Y : Slot → Matrix D F ℂ} (h : tupleMass Y = 1) :
    ∃ U : ℝ → Slot → Matrix D F ℂ, Tendsto U (𝓝[>] 0) (𝓝 Y) ∧
      ∀ t : ℝ, 0 < t → tupleMass (U t) = 1 ∧ ∀ i, 0 < masses (U t) i := by
  obtain ⟨j,hj⟩ := has_block h
  let X := fill Y (Y j)
  have hc : Continuous X := fill_continuous _ _
  have hx : X 0 = Y := fill_zero _ _
  have hm : Continuous (fun t => tupleMass (X t)) := by
    simp only [← mass_sum]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (masses_continuous.comp hc)
  let r (t : ℝ) := (√(tupleMass (X t)))⁻¹
  have hr : ContinuousAt r 0 := hm.continuousAt.sqrt.inv₀ (by rw [hx,h]; norm_num)
  have h₀ : r 0 = 1 := by simp [r,hx,h]
  refine ⟨fun t => r t • X t,?_,?_⟩
  · have hl := (hr.smul hc.continuousAt).continuousWithinAt (s := Ioi (0:ℝ))
    have hlim : Tendsto (fun t => r t • X t) (𝓝[>] 0) (𝓝 (r 0 • X 0)) := hl.tendsto
    rw [h₀,hx,one_smul] at hlim
    exact hlim
  intro t ht
  have hp : ∀ i, 0 < masses (X t) i := fill_positive Y hj ht
  have hm' : 0 < tupleMass (X t) := by
    rw [← mass_sum]
    exact Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
  have hr' : 0 < r t := inv_pos.mpr (Real.sqrt_pos.mpr hm')
  refine ⟨?_,fun i => ?_⟩
  · rw [← mass_sum]
    simp only [masses_scale,← Finset.mul_sum,mass_sum,r,inv_pow,Real.sq_sqrt hm'.le,
      inv_mul_cancel₀ hm'.ne']
  · rw [masses_scale]
    exact mul_pos (sq_pos_of_pos hr') (hp i)

end Six

end StrongAdditivity
