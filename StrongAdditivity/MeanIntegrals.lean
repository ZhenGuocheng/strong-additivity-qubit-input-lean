import StrongAdditivity.SpectralEntries
import StrongAdditivity.MeanOperators
import StrongAdditivity.RealResolvent

/-! # Resolvent and power integrals for the logarithm and the two operators -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {A B H X Y D Z : RMat} {U : OBasis} {d : Fin 3 → ℝ}

namespace Axes
variable (e : Axes A)

theorem log_integral :
    Entries (Ioi 0) (fun t => e.R t - (t+1)⁻¹ • (1 : RMat)) (-e.logarithm) := by
  apply Entries.of_inside (U := e.U)
  intro i j
  have h₁ : inside e.U 1 = 1 := toC_injective (by simp)
  have hm : Integrates (Ioi 0) (reduced (e.d i)) (-Real.log (e.d i)) :=
    reduced_integral (e.pos i)
  by_cases hij : i = j
  · subst j
    simp only [inside_sub,e.R_entry,inside_smul,h₁,inside_neg,logarithm,inside_outside,
      Matrix.sub_apply,Matrix.diagonal_apply_eq,Matrix.smul_apply,Matrix.one_apply_eq,
      smul_eq_mul,mul_one,Matrix.neg_apply]
    exact hm
  simp only [inside_sub,e.R_entry,inside_smul,h₁,inside_neg,logarithm,inside_outside,
    Matrix.sub_apply,Matrix.diagonal_apply_ne _ hij,Matrix.smul_apply,Matrix.one_apply_ne hij,
    smul_eq_mul,mul_zero,sub_zero,Matrix.neg_apply,neg_zero]
  exact ⟨integrableOn_zero,by simp⟩

theorem differential_integral (H : RMat) :
    Entries (Ioi 0) (fun t => e.R t * H * e.R t) (e.L H) := by
  apply Entries.of_inside (U := e.U)
  intro i j
  have hm : Integrates (Ioi 0) (resProduct (e.d j) (e.d i))
      (dslope Real.log (e.d j) (e.d i)) := product_integral (e.pos j) (e.pos i)
  simp only [inside_mul,e.R_entry,Matrix.diagonal_mul,Matrix.mul_diagonal,e.L_entry]
  convert hm.right (inside e.U H i j) using 1
  funext t
  rw [resProduct]
  ring

def power (e : Axes A) (s : ℝ) : RMat :=
  outside e.U (diagonal (fun i => e.d i ^ s))

theorem omega_integral (H : RMat) :
    Entries (Ioc 0 1) (fun s => e.power s * H * e.power (1-s)) (e.omega H) := by
  apply Entries.of_inside (U := e.U)
  intro i j
  have hm : Integrates (Ioc 0 1) (bridge (e.d i) (e.d j)) (meanLog (e.d i) (e.d j)) := by
    have hh := mean_integral (e.pos i) (e.pos j)
    rw [intervalIntegral.integral_of_le zero_le_one] at hh
    exact ⟨((bridge_continuous _ _).intervalIntegrable (μ := volume) 0 1).1,hh⟩
  simp only [inside_mul,power,inside_outside,Matrix.diagonal_mul,Matrix.mul_diagonal,e.omega_entry]
  rw [mean_swap]
  convert hm.right (inside e.U H i j) using 1
  funext s
  rw [bridge_powers (e.pos i) (e.pos j)]
  ring

end Axes

end Six

end StrongAdditivity
