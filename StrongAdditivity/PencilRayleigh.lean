import StrongAdditivity.SpectrumControl
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp

/-! # Rayleigh quotients for nonnormal pencils with Hermitian coefficients -/

noncomputable section
namespace StrongAdditivity.Reflection
open Polynomial Matrix Filter Topology
open scoped Matrix.Norms.Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped ComplexOrder

def pencil (A B : Matrix ι ι ℂ) (z : ℂ) := A + z • B

def cap (A : Matrix ι ι ℂ) := ∑ i, ∑ j, ‖A i j‖

def energy (v : ι → ℂ) := (star v ⬝ᵥ v).re

def ray (A : Matrix ι ι ℂ) (v : ι → ℂ) := (star v ⬝ᵥ A *ᵥ v).re / energy v

omit [DecidableEq ι] in
theorem energy_pos {v : ι → ℂ} (hv : v ≠ 0) : 0 < energy v :=
  (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv)).1

omit [DecidableEq ι] in
theorem ray_le (A : Matrix ι ι ℂ) {v : ι → ℂ} (hv : v ≠ 0) : |ray A v| ≤ cap A := by
  have he (i : ι) : ‖v i‖ ^ 2 ≤ energy v := by
    have h : energy v = ∑ j, ‖v j‖ ^ 2 := by
      simp [energy,dotProduct,Complex.re_sum,Complex.sq_norm,Complex.normSq_apply]
    rw [h]
    exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [ray,abs_div,abs_of_pos (energy_pos hv),div_le_iff₀ (energy_pos hv)]
  apply (Complex.abs_re_le_norm _).trans
  simp only [cap,mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul,norm_mul,Pi.star_apply,norm_star,← mul_assoc,mul_comm _ ‖A i j‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖v i‖ - ‖v j‖),he i,he j])
    (norm_nonneg _)

omit [DecidableEq ι] in
theorem ray_pos {A : Matrix ι ι ℂ} (ha : A.PosSemidef) {v : ι → ℂ} (hv : v ≠ 0) :
    0 ≤ ray A v :=
  div_nonneg (Complex.nonneg_iff.mp (ha.dotProduct_mulVec_nonneg v)).1 (energy_pos hv).le

theorem eigvec {M : Matrix ι ι ℂ} {u : ℂ} (hu : u ∈ spectrum ℂ M) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ M *ᵥ v = u • v := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,Polynomial.IsRoot.def,eval_charpoly] at hu
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hu
  rw [sub_mulVec,show Matrix.scalar ι u = u • (1 : Matrix ι ι ℂ) by
    ext i j; simp [Matrix.scalar,diagonal_apply,Matrix.one_apply],
    smul_mulVec,one_mulVec,sub_eq_zero] at he
  exact ⟨v,hv,he.symm⟩

theorem rayleigh {A B : Matrix ι ι ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian)
    {z u : ℂ} (hu : u ∈ spectrum ℂ (pencil A B z)) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ u = (ray A v : ℂ) + z * ray B v := by
  obtain ⟨v,hv,ht⟩ := eigvec hu
  have hm := congrArg (fun w => star v ⬝ᵥ w) ht
  simp only [pencil,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul] at hm
  have hx (M : Matrix ι ι ℂ) (h : M.IsHermitian) :
      ((star v ⬝ᵥ M *ᵥ v).re : ℂ) = star v ⬝ᵥ M *ᵥ v :=
    Complex.ext rfl (show 0 = (star v ⬝ᵥ M *ᵥ v).im from
      (h.im_star_dotProduct_mulVec_self v).symm)
  have h1 := dotProduct_star_self_pos_iff.mpr hv
  have hd : (energy v : ℂ) = star v ⬝ᵥ v := Complex.ext rfl (Complex.pos_iff.mp h1).2
  refine ⟨v,hv,?_⟩
  simp only [ray,Complex.ofReal_div,hx A ha,hx B hb,hd]
  rw [← mul_div_assoc,← add_div,hm,mul_div_cancel_right₀ _ h1.ne']

end StrongAdditivity.Reflection
