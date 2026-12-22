import StrongAdditivity.LinkMultiplier
import StrongAdditivity.FlowDerivative

/-! # First and second derivatives of a finite sum of gap frequencies -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open IntegralProbe Frequency
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A] {X P Q : CMatrix A} {s t : ℝ}

def spin (X : CMatrix A) (a : A → A → ℂ) (i j : A) :=
  a i j * (-Complex.I * (logGap X X i j : ℂ))

def loopSeries (X : CMatrix A) (a : A → A → ℂ) (s : ℝ) :=
  ∑ i, ∑ j, a i j * wave (-s) (logGap X X i j)

theorem deriv_series (X : CMatrix A) (a : A → A → ℂ) (s : ℝ) :
    HasDerivAt (loopSeries X a) (loopSeries X (spin X a) s) s := by
  unfold loopSeries
  apply HasDerivAt.fun_sum (A := fun i t => ∑ j, a i j * wave (-t) (logGap X X i j))
  intro i _
  apply HasDerivAt.fun_sum (A := fun j t => a i j * wave (-t) (logGap X X i j))
  intro j _
  convert (deriv_wave (hasDerivAt_id' s).neg (logGap X X i j)).const_mul (a i j) using 1
  simp only [spin,Pi.neg_apply,Complex.ofReal_neg,Complex.ofReal_one]
  ring

theorem second_norm (X : CMatrix A) (a : A → A → ℂ) (s : ℝ) :
    ‖loopSeries X (spin X (spin X a)) s‖ ≤
      ∑ i, ∑ j, ‖a i j‖ * (logGap X X i j)^2 := by
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  simp [spin,mul_assoc]
  simp [← sq]

end StrongAdditivity
