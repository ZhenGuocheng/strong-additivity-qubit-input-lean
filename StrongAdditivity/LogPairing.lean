import StrongAdditivity.LogResolvent
import StrongAdditivity.MixedFrame
import StrongAdditivity.UnitAverage

/-! # Resolvent formulas for a logarithm difference and for the trace Hessian -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]

theorem avg_res_pair {X Y : CMatrix A} {U V : BasisU A} {x y : A → ℝ}
    (hx : inFrame U X = realDiag x) (hy : inFrame V Y = realDiag y)
    (hx' : ∀ i, 0 < x i) (hy' : ∀ j, 0 < y j) (M D : CMatrix A) :
    Averages (fun t => trPair M (logRes X t * D * logRes Y t))
      (∑ i, ∑ j, dslope Real.log (y i) (x j) *
        (between V U M i j * between U V D j i).re) := by
  have h (i j : A) := (Averages.kernel (hy' i) (hx' j)).mul_const
    (between V U M i j * between U V D j i).re
  refine (Averages.sum fun i => Averages.sum (h i)).congr ?_
  intro t ht
  rw [trPair, between_trace V U]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [between_right U (frame_logRes hy hy' ht), between_left V (frame_logRes hx hx' ht)]
  rw [← Complex.re_ofReal_mul, logKernel, Complex.ofReal_mul]
  congr 1
  ring

theorem avg_log_diff {X Y : CMatrix A} (hx : X.PosDef) (hy : Y.PosDef) (M : CMatrix A) :
    Averages (fun t => trPair M (logRes X t * (X - Y) * logRes Y t))
      (trPair M (cfc Real.log X - cfc Real.log Y)) := by
  let U := hx.isHermitian.eigenvectorUnitary
  let V := hy.isHermitian.eigenvectorUnitary
  have hx₁ := hermitian_frame hx.isHermitian
  have hy₁ := hermitian_frame hy.isHermitian
  have h := avg_res_pair hx₁ hy₁ hx.eigenvalues_pos hy.eigenvalues_pos M (X - Y)
  rw [trPair, between_trace V U]
  convert h using 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [between_cfc_diff hx₁ hy₁, mul_left_comm, Complex.re_ofReal_mul]

theorem avg_log_form {X : CMatrix A} {U : BasisU A} {d : A → ℝ}
    (hx : inFrame U X = realDiag d) (hd : ∀ i, 0 < d i) (D : CMatrix A) :
    Averages (fun t => trPair Dᴴ (logRes X t * D * logRes X t))
      (gHessian U d D) := by
  have h := avg_res_pair hx hx hd hd Dᴴ D
  rw [gHessian, Finset.sum_comm]
  convert h using 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [between_adj, Matrix.conjTranspose_apply, mul_comm (star _), Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re]
  rfl

end StrongAdditivity
