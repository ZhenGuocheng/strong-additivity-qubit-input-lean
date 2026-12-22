import StrongAdditivity.MixedMoments
import StrongAdditivity.LinkComparison
import StrongAdditivity.FourierWeights
import StrongAdditivity.KernelError

/-! # Exponential decay in the source weight with left and right actions -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation.Samples Harmonic Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {x y V T S Z : CMatrix A} {p c d : ℝ} {m : LinkKind}

def shiftCost (p : ℝ) (x y : CMatrix A) :=
  8 * (HS x + √(p⁻¹)*HS y)

def fourierTailCost (p : ℝ) (x y T S : CMatrix A) :=
  (‖T‖ + ‖relativeLink y y S‖) * shiftCost p x y

omit [DecidableEq A] in
theorem shiftCost_pos (p : ℝ) (x y : CMatrix A) : 0 ≤ shiftCost p x y := by
  have h := HS_nonneg x
  have h' := HS_nonneg y
  unfold shiftCost
  positivity

theorem fourierTailCost_pos (p : ℝ) (x y T S : CMatrix A) : 0 ≤ fourierTailCost p x y T S :=
  mul_nonneg (by positivity) (shiftCost_pos _ _ _)

theorem weighted_shift (hx : IsUnit x) (hy : IsUnit y) (hp : 0 < p)
    (hg : comparableAt m p x y) (hh : comparableAt m p y x) (c : ℝ) :
    HS (spectralShift x y (linkV m x y) (outputKernel m) c * leftRoot y) ≤
      shiftCost p x y * Real.exp (-|c|/4) := by
  have he := weighted_shift_sq hx hy (output_decay m) (linkV m x y) c
  rw [root_link_hs] at he
  have hb := (HS_mul_left (relativeLink x y (linkV m x y)) (leftRoot y)).trans
    (mul_le_mul_of_nonneg_right (weightedV hx hy hp hg hh).1 (HS_nonneg _))
  rw [hs_root] at hb
  have hu := HS_nonneg x
  have hv := HS_nonneg y
  apply le_of_sq_le_sq _ (mul_nonneg (shiftCost_pos _ _ _) (Real.exp_pos _).le)
  apply he.trans
  rw [shiftCost,mul_right_comm 8]
  rw [mul_pow (8 * _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [add_sq]
  exact add_le_add (le_add_of_nonneg_right (by positivity))
    (pow_le_pow_left₀ (HS_nonneg _) hb 2)

theorem bracket_weight (hy : IsUnit y) (T S Z : CMatrix A) :
    linkError T S y Z ≤ (‖T‖ + ‖relativeLink y y S‖)*HS (Z*leftRoot y) := by
  have he : linkBracket T S (leftRoot y) Z =
      T*(Z*leftRoot y) - (Z*leftRoot y)*relativeLink y y S := by
    rw [linkBracket,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,
      relative_link hy]
  rw [linkError,he,add_mul]
  exact (HS_sub _ _).trans (add_le_add (HS_mul_left _ _) (HS_mul_right _ _))

theorem weighted_bracket (hx : IsUnit x) (hy : IsUnit y) (hp : 0 < p)
    (hg : comparableAt m p x y) (hh : comparableAt m p y x) (T S : CMatrix A) (c : ℝ) :
    linkError T S y (spectralShift x y (linkV m x y) (outputKernel m) c) ≤
      fourierTailCost p x y T S * Real.exp (-|c|/4) := by
  rw [fourierTailCost,mul_assoc]
  exact (bracket_weight hy _ _ _).trans
    (mul_le_mul_of_nonneg_left (weighted_shift hx hy hp hg hh c) (by positivity))

theorem unweight (hy : IsUnit y) (Z : CMatrix A) :
    HS Z ≤ ‖(leftRoot y)⁻¹‖ * HS (Z*leftRoot y) := by
  have he := HS_mul_right (Z*leftRoot y) (leftRoot y)⁻¹
  rwa [Matrix.mul_assoc,root_left_cancel hy,Matrix.mul_one] at he

end StrongAdditivity.IntegralProbe
