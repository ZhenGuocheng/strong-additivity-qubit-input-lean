import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import StrongAdditivity.PenaltyDensity

/-! # Reciprocal changes of variables for each of the two positive half-lines -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem reciprocal_range (a : ℝ) :
    (fun t : ℝ => t⁻¹-a) '' (Ioo 0 1) = Ioi (1-a) := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact sub_lt_sub_right (one_lt_inv₀ ht.1 |>.mpr ht.2) _
  intro hz
  have h : 1 < z+a := by linarith [mem_Ioi.mp hz]
  exact ⟨(z+a)⁻¹,⟨inv_pos.mpr (by linarith),inv_lt_one_of_one_lt₀ h⟩,
    by simp⟩

theorem reciprocal_inj (a : ℝ) : InjOn (fun t : ℝ => t⁻¹-a) (Ioo 0 1) :=
  fun _ _ _ _ h => inv_injective (sub_left_inj.mp h)

theorem reciprocal_deriv (a t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt (fun x : ℝ => x⁻¹-a) (-(t^2)⁻¹) (Ioo 0 1) t := by
  simpa [div_eq_mul_inv] using! (((hasDerivAt_id' t).inv ht.1.ne').sub_const a).hasDerivWithinAt (s := Ioo 0 1)

omit [CompleteSpace V] in
theorem reciprocal_integrable (a : ℝ) (f : ℝ → V) :
    IntegrableOn (fun t : ℝ => (t^2)⁻¹ • f (t⁻¹-a)) (Ioc 0 1) ↔
      IntegrableOn f (Ioi (1-a)) := by
  rw [← reciprocal_range,integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioo (reciprocal_deriv a) (reciprocal_inj a) f]
  simp only [abs_neg,abs_inv,abs_pow,sq_abs]
  exact integrableOn_Ioc_iff_integrableOn_Ioo

omit [CompleteSpace V] in
theorem reciprocal_integral (a : ℝ) (f : ℝ → V) :
    (∫ t : ℝ in Ioc 0 1, (t^2)⁻¹ • f (t⁻¹-a)) = ∫ x in Ioi (1-a), f x := by
  rw [← reciprocal_range,integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo (reciprocal_deriv a) (reciprocal_inj a) f]
  simp only [abs_neg,abs_inv,abs_pow,sq_abs,integral_Ioc_eq_integral_Ioo]

omit [CompleteSpace V] in
theorem scale_integrable {b : ℝ} (hb : 0 < b) (f : ℝ → V) :
    IntegrableOn (fun t : ℝ => b • f (b*t)) (Ioi 0) ↔ IntegrableOn f (Ioi 0) := by
  have hr : (fun x => b*x) '' (Ioi 0) = Ioi 0 := by
    ext y
    exact ⟨by rintro ⟨x,hx,rfl⟩; exact mul_pos hb hx,fun hy => ⟨y/b,div_pos hy hb,
      mul_div_cancel₀ _ hb.ne'⟩⟩
  have hd (x : ℝ) (_ : x ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun y => b*y) b (Ioi 0) x := by
    simpa using! ((hasDerivAt_id' x).const_mul b).hasDerivWithinAt (s := Ioi 0)
  have hi : InjOn (fun x => b*x) (Ioi 0) := fun _ _ _ _ h => mul_left_cancel₀ hb.ne' h
  have hh := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hi f
  rwa [hr,abs_of_pos hb,iff_comm] at hh

end StrongAdditivity.IntegralProbe
