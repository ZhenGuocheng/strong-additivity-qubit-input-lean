import StrongAdditivity.RatioBound
import StrongAdditivity.WaveRemainder
import StrongAdditivity.MixedPhases
import StrongAdditivity.HilbertSchmidt

/-! # Uniform second-order error from the two ratio moments -/

noncomputable section
namespace StrongAdditivity.Imaginary
open QIT Matrix
open Frequency Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {X Y : CMatrix A} {U : BasisU A} {V : BasisU B} {s t r : ℝ}

variable {T : CMatrix B} {M : Matrix A B ℂ} {x : A → ℝ} {y : B → ℝ}

theorem point_error (hx : inFrame U X = realDiag x) (hy : inFrame V T = realDiag y)
    (hl : M*Mᴴ ≤ X) (hr : Mᴴ*M ≤ T) (t : ℝ) (i : A) (j : B)
    (hp : 0 ≤ x i) (hq : 0 ≤ y j) :
    Complex.normSq (between U V (error X T M t) i j) ≤
      1024*t^4 * (x i/y j * Complex.normSq (between U V M i j) +
        y j/x i * Complex.normSq (between U V M i j)) := by
  rw [error_entry hx hy,Complex.normSq_mul,← add_mul,← mul_assoc]
  rcases hp.eq_or_lt with h|h
  · simp [left_support hx hl V h.symm j]
  rcases hq.eq_or_lt with k|k
  · simp [right_support hy hr U k.symm i]
  refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
  rw [Complex.normSq_eq_norm_sq]
  exact scalar_remainder t h k

theorem total_error (hl : M*Mᴴ ≤ X) (hr : Mᴴ*M ≤ T) (t : ℝ) :
    HS (error X T M t)^2 ≤ 1024*t^4 * (X.trace.re+T.trace.re) := by
  have hp := (posSemidef_self_mul_conjTranspose M).nonneg.trans hl
  have hq := (posSemidef_conjTranspose_mul_self M).nonneg.trans hr
  let h := nonneg_iff_posSemidef.mp hp
  let k := nonneg_iff_posSemidef.mp hq
  have hx := hermitian_frame h.isHermitian
  have hy := hermitian_frame k.isHermitian
  rw [HS_sq,sum_between h.isHermitian.eigenvectorUnitary k.isHermitian.eigenvectorUnitary]
  apply le_trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum fun j _ =>
    point_error hx hy hl hr t i j (h.eigenvalues_nonneg i) (k.eigenvalues_nonneg j)))
  simp only [← Finset.mul_sum,Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (ratio_bound hp k.isHermitian hx hy hr)
      (inverse_ratio_bound h.isHermitian hq hx hy hl)) (by positivity)

end StrongAdditivity.Imaginary
