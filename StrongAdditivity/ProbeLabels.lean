import StrongAdditivity.ProbeParameters
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! # The triangular and positive square-root label maps -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Matrix.Norms.L2Operator

def shear (z : Parameter) : CMatrix Bool :=
  of fun i j => if i = j then 1 else if i then 0 else (mix z : ℂ)

def correlation (z : Parameter) : CMatrix Bool :=
  of fun i j => if i = j then 1 else (mix z : ℂ)

def root (z : Parameter) := CFC.sqrt (correlation z)

theorem correlation_lower (z : Parameter) {a : ℝ} (ha : a ≤ 1/2) :
    a • (1 : CMatrix Bool) ≤ correlation z := by
  let L : Matrix Bool Unit ℂ := of fun _ _ => 1
  have he : correlation z = (1-mix z) • (1 : CMatrix Bool) + mix z • (L * Lᴴ) := by
    ext i j
    by_cases h : i = j <;> simp [correlation,L,h,Matrix.mul_apply,Complex.real_smul]
  rw [he]
  apply le_add_of_le_of_nonneg
  · exact smul_le_smul_of_nonneg_right (by linarith [(mix_range z).2]) zero_le_one
  exact smul_nonneg (mix_range z).1 (posSemidef_self_mul_conjTranspose _).nonneg

theorem correlation_nonneg (z : Parameter) : 0 ≤ correlation z :=
  (zero_smul ℝ (1 : CMatrix Bool)).symm.trans_le (correlation_lower z (by norm_num))

theorem root_gram (z : Parameter) : root z * (root z)ᴴ = correlation z := by
  have hh := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (correlation z))).isHermitian
  rw [root,hh.eq,CFC.sqrt_mul_sqrt_self _ (correlation_nonneg z)]

@[fun_prop] theorem continuous_root : Continuous root := by
  have hc : Continuous correlation := by
    refine continuous_matrix fun i j => ?_
    by_cases h : i = j <;> simp only [correlation,of_apply,h,↓reduceIte] <;> fun_prop
  exact CFC.continuousOn_sqrt.comp_continuous hc (fun z => correlation_nonneg z)

@[fun_prop] theorem continuous_shear : Continuous shear := by
  refine continuous_matrix fun i j => ?_
  cases i <;> cases j <;> simp [shear] <;> fun_prop

end StrongAdditivity.IntegralProbe
