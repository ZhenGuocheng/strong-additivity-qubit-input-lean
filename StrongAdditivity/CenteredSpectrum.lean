import StrongAdditivity.PencilMaximum
import StrongAdditivity.CenterError

/-! # Centering removes the common quadratic trace -/

noncomputable section
namespace StrongAdditivity.Reflection
open Polynomial Matrix Filter Topology
open scoped Matrix.Norms.Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Complex
variable {M N : Matrix ι ι ℂ}

theorem sum_scale {R : Type} [AddCommMonoid R] (M : Matrix ι ι ℂ) (z : ℂ) (f : ℂ → R) :
    spectralSum (z • M) f = spectralSum M (fun x => f (z*x)) := by
  have ht : aeval M (C z * X) = z • M := by
    rw [map_mul,aeval_C,aeval_X,Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,one_mul]
  unfold spectralSum
  rw [← ht,poly_spectrum,Multiset.map_map]
  simp

theorem sum_square (M : Matrix ι ι ℂ) :
    spectralSum M (fun x => x^2) = (M^2).trace := by
  have he := trace_poly M (X^2)
  rw [map_pow,aeval_X] at he
  convert he using 2
  funext x
  rw [eval_pow,eval_X]

theorem center_sum (M : Matrix ι ι ℂ) (z : ℂ) :
    spectralSum M (center z) =
      liftTrace 0 (z • M) - (z^2 * log (-I*z) * (M^2).trace).re := by
  rw [liftTrace,abs_zero,sum_scale,← sum_square,sum_mul,sum_re]
  unfold spectralSum
  rw [← Multiset.sum_map_sub]
  apply congrArg Multiset.sum
  apply congrArg (fun f : ℂ → ℝ => M.charpoly.roots.map f)
  funext x
  unfold center
  rw [show (z * x)^2 * log (-I*z) = z^2 * log (-I*z) * x^2 by ring]

theorem sum_constant (M : Matrix ι ι ℂ) (c : ℝ) :
    spectralSum M (fun _ => c) = Fintype.card ι * c := by
  simp [spectralSum,roots_card]

theorem sum_error {f g : ℂ → ℝ} {c : ℝ} (hh : ∀ x ∈ spectrum ℂ M, f x ≤ g x + c) :
    spectralSum M f ≤ spectralSum M g + Fintype.card ι * c := by
  rw [← sum_constant M c]
  have h := sum_le hh
  simpa only [spectralSum,Multiset.sum_map_add] using h

theorem sum_re_error {f : ℂ → ℂ} {z : ℂ} {c : ℝ}
    (hh : ∀ x ∈ spectrum ℂ M, (z^2 * f x).re ≤ center z x + c) :
    (z^2 * spectralSum M f).re ≤ spectralSum M (center z) + Fintype.card ι * c := by
  rw [sum_mul,sum_re]
  exact sum_error hh

theorem sum_re_upper {f : ℂ → ℂ} {z : ℂ} {c : ℝ}
    (hh : ∀ x ∈ spectrum ℂ M, center z x ≤ (z^2 * f x).re + c) :
    spectralSum M (center z) ≤ (z^2 * spectralSum M f).re + Fintype.card ι * c := by
  rw [sum_mul,sum_re]
  exact sum_error hh

end StrongAdditivity.Reflection
