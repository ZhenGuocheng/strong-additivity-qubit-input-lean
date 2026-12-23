import StrongAdditivity.DilationScalar
import StrongAdditivity.ImaginaryPower
import StrongAdditivity.SpectralSum
import StrongAdditivity.HilbertSchmidt

/-! # Hilbert–Schmidt bounds in two spectral frames -/

noncomputable section
namespace StrongAdditivity.Imaginary
open QIT Matrix
open Frequency Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {X Y : CMatrix A} {U : BasisU A} {V : BasisU B} {s t r : ℝ}

def singular (t : ℝ) (M : Matrix A B ℂ) := M * unitPhase (Mᴴ*M) t

theorem singular_diag {d : A → ℝ} (h : X.IsHermitian) (hx : inFrame U X = realDiag d)
    (t : ℝ) :
    inFrame U (singular t X) = diagonal (fun i => scalar t (d i)) := by
  have hs : inFrame U (X*X) = realDiag (fun i => d i * d i) := by
    rw [inFrame_mul,hx,realDiag_mul]
  rw [singular,h.eq,inFrame_mul,hx,phase_diag hs,realDiag,diagonal_mul_diagonal]
  rfl

theorem singular_diff {V : BasisU A} {x y : A → ℝ}
    (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (h : inFrame U X = realDiag x) (k : inFrame V Y = realDiag y)
    (t : ℝ) (i j : A) :
    between U V (singular t X - singular t Y) i j =
      (scalar t (x i) - scalar t (y j)) * between U V 1 i j := by
  have h₁ := complex_left V (singular_diag hx h t) 1 i j
  have h₂ := complex_right U (singular_diag hy k t) 1 i j
  rw [Matrix.mul_one] at h₁
  rw [Matrix.one_mul] at h₂
  rw [between_sub,Matrix.sub_apply,h₁,h₂,sub_mul,mul_comm _ (scalar t (y j))]

theorem hermitian_lipschitz (hx : X.IsHermitian) (hy : Y.IsHermitian) (t : ℝ) :
    HS (singular t X - singular t Y)^2 ≤ (1+4*t^2) * HS (X-Y)^2 := by
  let U := hx.eigenvectorUnitary
  let V := hy.eigenvectorUnitary
  rw [HS_sq,HS_sq,sum_between U V,sum_between U V,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hh := hermitian_frame hx
  have hk := hermitian_frame hy
  rw [singular_diff hx hy hh hk,between_diff hh hk,Complex.normSq_mul,Complex.normSq_mul,
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,Complex.norm_real,Real.norm_eq_abs]
  have h := pow_le_pow_left₀ (norm_nonneg _) (scalar_lipschitz t (hx.eigenvalues i)
    (hy.eigenvalues j)) 2
  rwa [mul_pow,Real.sq_sqrt (by positivity)] at h

end StrongAdditivity.Imaginary
