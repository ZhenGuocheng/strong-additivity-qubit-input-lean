import StrongAdditivity.LinkMultiplier
import StrongAdditivity.ProbeContinuity
import StrongAdditivity.LinkBracket

/-! # The weighted Hilbert–Schmidt error as a continuous function of the shift -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation.Samples Set
open scoped Kronecker Matrix.Norms.L2Operator
variable {I A : Type} [Fintype A] [DecidableEq A]
    {Y N : I → CMatrix A} {i k : I} {r c L : ℝ}

def linkError (T S y Z : CMatrix A) := HS (linkBracket T S (leftRoot y) Z)

theorem error_eq (T S y Z : CMatrix A) :
    linkError T S y Z = HS (linkBracket T S y Z) :=
  leftRoot_hs y (T*Z-Z*S)

def derivativeError (m : LinkKind) (x y T S : CMatrix A) (c : ℝ) :=
  linkError T S y (derivativeBlock m x y c)

theorem derivative_cont (m : LinkKind) (x y : CMatrix A) :
    Continuous (derivativeBlock m x y) := by
  have hk : Continuous (testKernel m) := by
    cases m
    · exact continuous_shiftKernel
    · exact Harmonic.psi_cont
  unfold derivativeBlock mixedKernel
  refine (continuous_const.matrix_mul (continuous_matrix fun i j => ?_)).matrix_mul continuous_const
  simp only [Matrix.of_apply]
  exact (Complex.continuous_ofReal.comp (hk.comp (continuous_id.add continuous_const))).mul
    continuous_const

theorem derivative_error_cont (m : LinkKind) (x y T S : CMatrix A) :
    Continuous (derivativeError m x y T S) := by
  have hc := derivative_cont m x y
  have hh : Continuous (fun c => linkBracket T S (leftRoot y) (derivativeBlock m x y c)) :=
    ((continuous_const.matrix_mul hc).sub (hc.matrix_mul continuous_const)).matrix_mul continuous_const
  unfold derivativeError linkError
  simp_rw [HS_sqrt]
  exact (continuous_sq.comp hh).sqrt

theorem derivative_error_pos (m : LinkKind) (x y T S : CMatrix A) (c : ℝ) :
    0 ≤ derivativeError m x y T S c := HS_nonneg _

end StrongAdditivity.IntegralProbe
