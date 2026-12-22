import StrongAdditivity.PositiveSubstitution

/-! # Folding the two tails of the penalty measure -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {r b : ℝ}

def weight (r : ℝ) := density r * min 1 (r ^ (2*(1/64)-1 : ℝ))

theorem weight_pos (hr : 0 < r) : 0 < weight r :=
  mul_pos (density_pos hr) (lt_min zero_lt_one (Real.rpow_pos_of_pos hr _))

theorem weight_left (hr : r ∈ Ioc (0:ℝ) 1) : weight r = density r := by
  rw [weight,min_eq_left (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2 (by norm_num)),
    mul_one]

theorem weight_right (hr : 1 ≤ r) : weight r = r ^ (-2+1/64 : ℝ) := by
  have hp := zero_lt_one.trans_le hr
  rw [weight,min_eq_right (Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)),density,
    ← Real.rpow_add hp]
  congr 1
  norm_num

theorem weight_reciprocal (hr : r ∈ Ioc (0:ℝ) 1) :
    (r^2)⁻¹ * weight r⁻¹ = density r * r := by
  have he : (r^2)⁻¹ = r ^ (-2:ℝ) := by rw [Real.rpow_neg hr.1.le,Real.rpow_two]
  rw [weight_right ((one_le_inv₀ hr.1).mpr hr.2),Real.inv_rpow hr.1.le,he,
    ← Real.rpow_neg hr.1.le,← Real.rpow_add hr.1,density,← Real.rpow_add_one hr.1.ne']
  congr 1
  norm_num

theorem weight_dilation (hr : 0 < r) (hb : 1 ≤ b) :
    b * weight (b*r) ≤ b ^ (-(1/64):ℝ) * weight r := by
  have hp := zero_lt_one.trans_le hb
  have hm : (b*r) ^ (2*(1/64)-1 : ℝ) ≤ r ^ (2*(1/64)-1 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hr (le_mul_of_one_le_left hr.le hb) (by norm_num)
  rw [weight,weight,← mul_assoc,← mul_assoc]
  have he : b * density (b*r) = b ^ (-(1/64):ℝ) * density r := by
    rw [density,density,Real.mul_rpow hp.le hr.le,← mul_assoc,mul_comm b,← Real.rpow_add_one hp.ne']
    norm_num
  rw [he]
  exact mul_le_mul_of_nonneg_left (min_le_min le_rfl hm)
    (mul_nonneg (Real.rpow_nonneg hp.le _) (density_pos hr).le)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem half_line (f : ℝ → V)
    (hl : IntegrableOn (fun r => density r • f r) (Ioc 0 1))
    (hr : IntegrableOn (fun r => density r • (r • f r⁻¹)) (Ioc 0 1)) :
    IntegrableOn (fun t => weight t • f t) (Ioi 0) ∧
    (∫ t in Ioi 0, weight t • f t) =
      ∫ r in Ioc 0 1, density r • (f r + r • f r⁻¹) := by
  let F := fun t => weight t • f t
  have he : EqOn (fun r => density r • f r) F (Ioc 0 1) :=
    fun r h => by simp only [F,weight_left h]
  have hj : EqOn (fun r => density r • (r • f r⁻¹)) (fun r : ℝ => (r^2)⁻¹ • F (r⁻¹-0))
      (Ioc 0 1) := by
    intro r h
    simp only [F,sub_zero,smul_smul,weight_reciprocal h]
  have h₁ := hl.congr_fun he measurableSet_Ioc
  have h₂ := (reciprocal_integrable 0 F).mp (hr.congr_fun hj measurableSet_Ioc)
  rw [sub_zero] at h₂
  have hu : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ h k => h.2.not_gt k
  refine ⟨hu ▸ h₁.union h₂,?_⟩
  have ht := reciprocal_integral 0 F
  rw [show (1:ℝ)-0=1 from sub_zero _] at ht
  simp only [smul_add]
  rw [integral_add hl hr,setIntegral_congr_fun measurableSet_Ioc he,
    setIntegral_congr_fun measurableSet_Ioc hj,ht,
    ← setIntegral_union hd measurableSet_Ioi h₁ h₂,hu]

end StrongAdditivity.IntegralProbe
