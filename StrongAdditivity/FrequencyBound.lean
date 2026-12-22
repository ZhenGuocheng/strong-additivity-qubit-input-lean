import StrongAdditivity.FrequencyPath
import StrongAdditivity.FrequencyCommutator

/-! # A dimension-independent bound for the entire interval of frequencies -/

noncomputable section
namespace StrongAdditivity.Frequency
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Set
variable {A : Type} [Fintype A] [DecidableEq A] {X Y : CMatrix A} {r b s t : ℝ}

theorem move_weight (hx : X.PosDef) (hy : Y.PosDef) (hr : 0 < r) (hc : r • Y ≤ X)
    (M : CMatrix A) : HS (M * CFC.sqrt Y) ≤ √(r⁻¹) * HS (M * CFC.sqrt X) := by
  apply gram_transfer hr
  have ha := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hb := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian
  rw [ha.eq,hb.eq,CFC.sqrt_mul_sqrt_self _ hx.posSemidef.nonneg,
    CFC.sqrt_mul_sqrt_self _ hy.posSemidef.nonneg]
  exact hc

theorem speed_le (hx : X.PosDef) (hy : Y.PosDef) (hr : 0 < r) (hc : r • Y ≤ X)
    (ht : |t| ≤ b) (hs : s ∈ Icc (0:ℝ) 1) :
    HS (speed (cfc Real.log X) (cfc Real.log Y) t s * CFC.sqrt Y) ≤
      b * (√(r⁻¹) * ((4 * (1+b)) *
        HS (commMat (CFC.sqrt X) (cfc Real.log X - cfc Real.log Y)))) := by
  have hh : (cfc Real.log X).IsHermitian := IsSelfAdjoint.cfc
  have hk : (cfc Real.log Y).IsHermitian := IsSelfAdjoint.cfc
  have hb := (abs_nonneg _).trans ht
  have hm : |t*s| ≤ b := by
    rw [abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hs.2).trans ht
  rw [speed,Matrix.smul_mul,HS_smul_complex,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,Matrix.mul_assoc,hs_left (hh.sub hk),
    Matrix.mul_assoc,show flow (cfc Real.log Y) (-t*s) * CFC.sqrt Y = _
      from power_root hy (-t*s),← Matrix.mul_assoc,power,hs_right hk]
  refine mul_le_mul ht ?_ (HS_nonneg _) hb
  refine (move_weight hx hy hr hc _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  exact (power_gap hx (t*s) _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm) (by norm_num)) (HS_nonneg _))

/-- Weighted comparison of the relative modular unitary and the exponential
of the difference of the two log matrices. No spectral lower cutoff occurs. -/
theorem interval_bound (hx : X.PosDef) (hy : Y.PosDef) (hr : 0 < r) (hc : r • Y ≤ X)
    (ht : |t| ≤ b) :
    HS (power X t * power Y (-t) * CFC.sqrt Y -
      flow (cfc Real.log X - cfc Real.log Y) t * CFC.sqrt Y) ≤
      b * (√(r⁻¹) * ((4 * (1+b)) *
        HS (commMat (CFC.sqrt X) (cfc Real.log X - cfc Real.log Y)))) := by
  have hh : (cfc Real.log X).IsHermitian := IsSelfAdjoint.cfc
  have hk : (cfc Real.log Y).IsHermitian := IsSelfAdjoint.cfc
  have he := path_HS (F := fun s => path (cfc Real.log X) (cfc Real.log Y) t s * CFC.sqrt Y)
    (fun s _ => (path_deriv hh hk t s).mul_const (CFC.sqrt Y))
    (fun _ hs => speed_le hx hy hr hc ht hs)
  simpa only [power,path,sub_self,sub_zero,mul_zero,mul_one,flow_zero,one_mul] using he

end StrongAdditivity.Frequency
