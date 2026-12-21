import StrongAdditivity.BlendPath
import StrongAdditivity.HalfComparison
import StrongAdditivity.PowerCommutator

/-! # Approximating a square root by the exponential of a logarithmic difference -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : CMatrix A} {r t : ℝ}

theorem blend_speed_le (hx : X.PosDef) (hy : Y.PosDef) (hr : 0 < r) (hr' : r ≤ 1)
    (h₁ : r • X ≤ Y) (h₂ : r • Y ≤ X) (ht : t ∈ Icc (0:ℝ) 1) :
    HS (blendSpeed X Y t) ≤ (1/2:ℝ) * (r⁻¹ * (√(r⁻¹) *
      HS (commMat (CFC.sqrt X) (cfc Real.log X - cfc Real.log Y)))) := by
  have ht' : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hl : (cfc Real.log X - cfc Real.log Y).IsHermitian :=
    IsSelfAdjoint.sub IsSelfAdjoint.cfc IsSelfAdjoint.cfc
  have hn := scaledExp_bound hl hr hr' (log_size hr hr' hx hy h₁ h₂) ht'
  rw [blendSpeed,HS_smul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (HS_mul_left _ _).trans (mul_le_mul hn ?_ (HS_nonneg _) (by positivity))
  exact (halfPower_compare hy hx hr hr' h₂ ht' _).trans
    (mul_le_mul_of_nonneg_left (blend_comm hx _ ht) (Real.sqrt_nonneg _))

theorem root_exponential (hx : X.PosDef) (hy : Y.PosDef) (hr : 0 < r) (hr' : r ≤ 1)
    (h₁ : r • X ≤ Y) (h₂ : r • Y ≤ X) :
    HS (CFC.sqrt X - scaledExp (cfc Real.log X - cfc Real.log Y) 1 * CFC.sqrt Y) ≤
      (1/2:ℝ) * (r⁻¹ * (√(r⁻¹) *
        HS (commMat (CFC.sqrt X) (cfc Real.log X - cfc Real.log Y)))) := by
  have he := path_HS (F := blendPath X Y) (D := blendSpeed X Y)
    (fun t _ => deriv_blendPath X Y t) (fun _ ht => blend_speed_le hx hy hr hr' h₁ h₂ ht)
  have hl : (cfc Real.log X - cfc Real.log Y).IsHermitian :=
    IsSelfAdjoint.sub IsSelfAdjoint.cfc IsSelfAdjoint.cfc
  simpa only [blendPath,sub_self,sub_zero,scaledExp_zero hl,halfPower_one hx,halfPower_one hy,
    halfPower_zero,one_mul,mul_one] using he

end StrongAdditivity
