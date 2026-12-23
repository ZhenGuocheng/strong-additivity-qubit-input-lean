import StrongAdditivity.SpectralCut
import StrongAdditivity.LogDeterminant
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Quadratic remainder for the matrix logarithm in the Schur formula -/

noncomputable section
namespace StrongAdditivity.Shear
open QIT Matrix
open MeasureTheory Filter Topology Set
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A] {Z X Y : CMatrix A}
    {d : A → ℝ} {x y s t r b h z : ℝ}

theorem scalar_log_error (ht : 0 ≤ t) :
    0 ≤ t - Real.log (1+t) ∧ t - Real.log (1+t) ≤ t^2/2 := by
  have hp := Real.log_le_sub_one_of_pos (show 0 < 1+t by positivity)
  refine ⟨by linarith,?_⟩
  let f (x : ℝ) := Real.log (1+x) - x + x^2/2
  have hd {x : ℝ} (hx : 0 ≤ x) : HasDerivAt f (x^2/(1+x)) x := by
    have h := hasDerivAt_id' x
    have he := (((h.const_add 1).log (by dsimp; positivity)).sub h).add
      ((h.pow 2).div_const 2)
    convert he using 1
    norm_num
    field_simp
    ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun _ hx => (hd hx).continuousAt.continuousWithinAt)
      (fun _ hx => (hd (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx' : 0 ≤ x := interior_subset hx
    rw [(hd hx').deriv]
    positivity
  have h := hm (mem_Ici.mpr (le_refl (0:ℝ))) (show t ∈ Ici 0 from ht) ht
  simp [f] at h
  linarith

def loss (X : CMatrix A) (s : ℝ) :=
  s * X.trace.re - Real.log (1 + s • X).det.re

theorem matrix_log_error (hx : 0 ≤ X) (hs : 0 ≤ s) :
    0 ≤ loss X s ∧ loss X s ≤ s^2/2 * (X*X).trace.re := by
  let h := (nonneg_iff_posSemidef.mp hx).isHermitian
  let d := h.eigenvalues
  have hd (i) : 0 ≤ d i := (nonneg_iff_posSemidef.mp hx).eigenvalues_nonneg i
  have h₀ := hermitian_frame h
  have h₁ : inFrame h.eigenvectorUnitary (s • X) = realDiag (fun i => s*d i) := by
    rw [inFrame_smul,h₀,realDiag_smul]
  have h₂ : inFrame h.eigenvectorUnitary (X*X) = realDiag (fun i => d i*d i) := by
    rw [inFrame_mul,h₀,realDiag_mul]
  have hh : (1 + s • X).det.re = ∏ i, (1+s*d i) := by
    rw [add_comm]
    simpa only [one_smul] using Six.det_shift h₁ 1
  have hm (i) : 0 < 1+s*d i := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hs (hd i))
  rw [loss,Six.diag_trace h₀,Six.diag_trace h₂,hh,Real.log_prod (fun i _ => (hm i).ne'),
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg fun i _ => (scalar_log_error (mul_nonneg hs (hd i))).1
  refine Finset.sum_le_sum fun i _ => ?_
  exact (scalar_log_error (mul_nonneg hs (hd i))).2.trans_eq (by ring)

end StrongAdditivity.Shear
