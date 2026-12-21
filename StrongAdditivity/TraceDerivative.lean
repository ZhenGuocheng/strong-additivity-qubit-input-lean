import StrongAdditivity.DividedDifferences
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # First derivative of the homogeneous entropy -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A]

theorem deriv_trace_real {M : ℝ → CMatrix A} {D : CMatrix A} {x : ℝ}
    (h : HasDerivAt M D x) :
    HasDerivAt (fun t => (M t).trace.re) D.trace.re x := by
  have hc : HasDerivAt (fun t => (M t).trace) D.trace x :=
    HasDerivAt.fun_sum (A := fun i t => M t i i) (A' := fun i => D i i)
      (fun i _ => matrixDeriv_iff.mp h i i)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc

theorem deriv_phi {x : ℝ} (hx : 0 < x) : HasDerivAt phi (Real.log x + 1) x := by
  simpa [mul_inv_cancel₀ hx.ne'] using!
    (hasDerivAt_id' x).mul (Real.hasDerivAt_log hx.ne')

theorem phi_differentiable : DifferentiableOn ℝ phi (Set.Ioi 0) :=
  fun _ hx => (deriv_phi hx).differentiableAt.differentiableWithinAt

theorem log_differentiable : DifferentiableOn ℝ Real.log (Set.Ioi 0) :=
  fun _ hx => (Real.hasDerivAt_log (ne_of_gt hx)).differentiableAt.differentiableWithinAt

def gVelocity (P D : CMatrix A) : ℝ := ((cfc Real.log P + 1) * D).trace.re

theorem trace_phi_formula {P : CMatrix A} {U : BasisU A} {d : A → ℝ}
    (hs : inFrame U P = realDiag d) (hd : ∀ i, 0 < d i) (D : CMatrix A) :
    (matrixDifferential phi U d D).trace.re = gVelocity P D := by
  rw [gVelocity, ← inFrame_trace U (matrixDifferential _ _ _ _),
    ← inFrame_trace U ((cfc Real.log P + 1) * D), inFrame_mul, inFrame_add, inFrame_one,
    frame_cfc hs, Matrix.add_mul, one_mul]
  apply congrArg Complex.re
  apply Finset.sum_congr rfl
  intro i _
  simp only [diag_apply, differential_entry, dslope_same, (deriv_phi (hd i)).deriv,
    Matrix.add_apply, realDiag, Matrix.diagonal_mul, Complex.ofReal_add, Complex.ofReal_one,
    add_mul, one_mul]

theorem deriv_g {M : ℝ → CMatrix A} {D : CMatrix A} {x : ℝ}
    (hD : HasDerivAt M D x) (hp : (M x).PosDef)
    (hh : ∀ᶠ t in 𝓝 x, (M t).IsHermitian) :
    HasDerivAt (fun t => g (M t)) (gVelocity (M x) D) x := by
  have hs := hermitian_frame hp.isHermitian
  rw [← trace_phi_formula hs hp.eigenvalues_pos]
  exact deriv_trace_real (deriv_cfc_positive phi_differentiable hD hp hh hs hp.eigenvalues_pos)

def gHessian (U : BasisU A) (d : A → ℝ) (D : CMatrix A) : ℝ :=
  ∑ i, ∑ j, dslope Real.log (d j) (d i) * Complex.normSq (inFrame U D i j)

theorem trace_log_formula (U : BasisU A) (d : A → ℝ) {D : CMatrix A} (h : D.IsHermitian) :
    (matrixDifferential Real.log U d D * D).trace.re = gHessian U d D := by
  have he : (inFrame U D)ᴴ = inFrame U D := by rw [← inFrame_adjoint, h.eq]
  rw [← inFrame_trace U, inFrame_mul, Matrix.trace, gHessian, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hc : inFrame U D j i = star (inFrame U D i j) :=
    congrArg (fun Z : CMatrix A => Z j i) he.symm
  rw [differential_entry, hc, mul_assoc, Complex.star_def, Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem deriv_g_velocity {M D : ℝ → CMatrix A} {x : ℝ} {E : CMatrix A}
    (hD : HasDerivAt M (D x) x) (hE : HasDerivAt D E x) (hp : (M x).PosDef)
    (hh : ∀ᶠ t in 𝓝 x, (M t).IsHermitian) (hd : (D x).IsHermitian)
    {U : BasisU A} {d : A → ℝ} (hs : inFrame U (M x) = realDiag d) (he : ∀ i, 0 < d i) :
    HasDerivAt (fun t => gVelocity (M t) (D t))
      (gHessian U d (D x) + gVelocity (M x) E) x := by
  have hlog := deriv_cfc_positive log_differentiable hD hp hh hs he
  have ht := deriv_trace_real ((hlog.add_const 1).mul hE)
  rw [Matrix.trace_add, Complex.add_re, trace_log_formula U d hd] at ht
  exact ht

end StrongAdditivity
