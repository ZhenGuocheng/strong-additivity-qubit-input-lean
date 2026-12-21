import StrongAdditivity.ScaledExp
import StrongAdditivity.MatrixSlope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Derivative of a scaled exponential in a fixed spectral basis -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A] {L : CMatrix A}

theorem deriv_realDiag {f g : ℝ → A → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s => f s i) (g t i) t) :
    HasDerivAt (fun s => realDiag (f s)) (realDiag (g t)) t := by
  apply matrixDeriv_iff.mpr
  intro i j
  by_cases he : i = j
  · subst j
    simp only [realDiag,Matrix.diagonal_apply_eq]
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (h i)
  · simp only [realDiag,Matrix.diagonal_apply_ne _ he]
    exact hasDerivAt_const _ _

theorem deriv_scaledExp (hl : L.IsHermitian) (t : ℝ) :
    HasDerivAt (scaledExp L) ((1/2 : ℝ) • (L * scaledExp L t)) t := by
  let U := hl.eigenvectorUnitary
  let d := hl.eigenvalues
  let f := fun s i => Real.exp (s*d i/2)
  let g := fun s i => (1/2 : ℝ) * (d i * f s i)
  have hd : HasDerivAt (fun s => realDiag (f s)) (realDiag (g t)) t := by
    apply deriv_realDiag (g := g)
    intro i
    have he := (((hasDerivAt_id' t).mul_const (d i)).div_const 2).exp
    convert he using 1
    simp only [g,f]
    ring
  have he (s : ℝ) : scaledExp L s = outFrame U (realDiag (f s)) := by
    apply inFrame_inj U
    rw [in_out_frame]
    exact scaledExp_diag (hermitian_frame hl) _
  have hg : (1/2 : ℝ) • (L * scaledExp L t) = outFrame U (realDiag (g t)) := by
    apply inFrame_inj U
    rw [inFrame_smul,inFrame_mul,in_out_frame,
      show inFrame U (scaledExp L t) = realDiag (f t) from scaledExp_diag (hermitian_frame hl) t,
      show inFrame U L = realDiag d from hermitian_frame hl,realDiag_mul,realDiag_smul]
  rw [hg,funext he]
  exact (hd.const_mul (U : CMatrix A)).mul_const _

theorem deriv_scaledExp_back (hl : L.IsHermitian) (t : ℝ) :
    HasDerivAt (fun s => scaledExp L (1-s)) (-(1/2 : ℝ) • (L * scaledExp L (1-t))) t := by
  have he := (deriv_scaledExp hl (1-t)).scomp t ((hasDerivAt_id' t).const_sub 1)
  simpa only [neg_smul,one_smul,Function.comp_def] using he

end StrongAdditivity
