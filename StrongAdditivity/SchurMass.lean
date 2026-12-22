import StrongAdditivity.SchurProfile

/-! # Integrating the geometric mean of two profiles at unequal scales -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {l m z : ℝ}

theorem last_mass (hl : 0 < l) (h : l ≤ m) :
    IntegrableOn (fun z => profile l z * profile m z) (Ioi m) ∧
    (∫ z in Ioi m, profile l z * profile m z) = 64 * (l/m) ^ (1/128:ℝ) := by
  have hm := hl.trans_le h
  let a := l ^ (1/128:ℝ) * m ^ (1/128:ℝ)
  have he : EqOn (fun z => profile l z * profile m z)
      (fun z : ℝ => a * z ^ (-65/64:ℝ)) (Ioi m) := by
    intro z hz
    have hb := (mem_Ioi.mp hz).le
    dsimp only [a]
    rw [profile_above hl (h.trans hb),profile_above hm hb,mul_mul_mul_comm,
      ← Real.rpow_add (hm.trans_le hb),show (-65/128+-65/128:ℝ) = -65/64 by norm_num]
  have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-65/64:ℝ) < -1) hm).const_mul a
  refine ⟨IntegrableOn.congr_fun hi he.symm measurableSet_Ioi,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hm,Real.div_rpow hl.le hm.le]
  unfold a
  rw [← mul_div_assoc,mul_neg,mul_assoc (l ^ _) (m ^ _),← Real.rpow_add hm,
    show (1/128+(-65/64+1):ℝ) = -(1/128) by norm_num,Real.rpow_neg hm.le]
  ring

theorem profile_mass (hl : 0 < l) (h : l ≤ m) :
    IntegrableOn (fun z => profile l z * profile m z) (Ioi 0) ∧
    (∫ z in Ioi 0, profile l z * profile m z) ≤ 67 * (l/m) ^ (1/128:ℝ) := by
  have hm := hl.trans_le h
  obtain ⟨hi,hb⟩ := first_mass hl hm
  obtain ⟨hj,hc⟩ := last_mass hl h
  have hd : Disjoint (Ioc (0:ℝ) m) (Ioi m) :=
    Set.disjoint_left.mpr fun _ a b => a.2.not_gt b
  rw [← Ioc_union_Ioi_eq_Ioi hm.le,setIntegral_union hd measurableSet_Ioi hi hj,hc]
  exact ⟨hi.union hj,by linarith [Real.rpow_pos_of_pos (div_pos hl hm) (1/128)]⟩

end StrongAdditivity.IntegralProbe
