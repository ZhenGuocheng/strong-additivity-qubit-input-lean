import StrongAdditivity.TestTaylor

/-! # Right derivatives at the endpoint and quadratic error bounds -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation.Samples Set
open scoped Kronecker Matrix.Norms.L2Operator
variable {I A : Type} [Fintype A] [DecidableEq A]
    {Y N : I → CMatrix A} {i k : I} {r c L : ℝ}
variable {m : LinkKind}

theorem matrix_taylor_right {F : ℝ → CMatrix A} {D : CMatrix A}
    (h : ∀ᶠ r in 𝓝[≥] (0:ℝ), ‖F r - r • D‖ ≤ L*r^2) :
    F 0 = 0 ∧ HasDerivWithinAt F D (Ici 0) 0 := by
  have hz : F 0 = 0 := by
    simpa using h.self_of_nhdsWithin (show (0:ℝ) ∈ Ici 0 by simp)
  refine ⟨hz,hasDerivWithinAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr ?_)⟩
  intro ε hε
  have he : ∀ᶠ r in 𝓝[≥] (0:ℝ), L*r < ε :=
    (show Continuous (fun r : ℝ => L*r) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (show L*0 < ε by simpa))
  filter_upwards [h,he,self_mem_nhdsWithin] with r hr h₁ h₂
  have hn : 0 ≤ r := h₂
  rw [hz,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg hn]
  exact hr.trans (by rw [sq,← mul_assoc]; exact mul_le_mul_of_nonneg_right h₁.le hn)

theorem first_variation (h : ∀ i, IsUnit (Y i)) (hh : Controlled m Y i k c L)
    (b : Bool) :
    tile b (!b) (testLog m Y i k c 0) = 0 ∧
    HasDerivWithinAt (fun r => tile b (!b) (testLog m Y i k c r))
      (tile b (!b) (firstLog m (baseFactor Y i k c))) (Ici 0) 0 := by
  apply matrix_taylor_right (F := fun r => tile b (!b) (testLog m Y i k c r))
    (L := 40*(2*L)^2)
  have hs : ∀ᶠ r in 𝓝[≥] (0:ℝ), 8*L*r < 1 :=
    (show Continuous (fun r : ℝ => 8*L*r) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (show 8*L*0 < 1 by norm_num))
  filter_upwards [hs,Icc_mem_nhdsGE (show (0:ℝ) < 1/2 by norm_num)] with r hh' hr
  exact off_taylor h hh hr hh'.le b

end StrongAdditivity.IntegralProbe
