import StrongAdditivity.ImaginaryPower

/-! # The mixed imaginary-power path in spectral coordinates -/

noncomputable section
namespace StrongAdditivity.Imaginary
open QIT Matrix
open Frequency Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {X Y : CMatrix A} {U : BasisU A} {V : BasisU B} {s t r : ℝ}

variable {T : CMatrix B} {M : Matrix A B ℂ} {x : A → ℝ} {y : B → ℝ}

def motion (X : CMatrix A) (T : CMatrix B) (M : Matrix A B ℂ) (t : ℝ) :=
  unitPhase X (-t) * M * unitPhase T t

def velocity (X : CMatrix A) (T : CMatrix B) (M : Matrix A B ℂ) :=
  M * cfc Real.log T - cfc Real.log X * M

def error (X : CMatrix A) (T : CMatrix B) (M : Matrix A B ℂ) (t : ℝ) :=
  motion X T M t - M - (Complex.I * (t:ℂ)) • velocity X T M

theorem wave_diff (x y t : ℝ) : factor (-t) x * factor t y =
    wave t (Real.log y-Real.log x) := by
  rw [factor,factor,wave,wave,wave,← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem motion_entry (hx : inFrame U X = realDiag x) (hy : inFrame V T = realDiag y)
    (M : Matrix A B ℂ) (t : ℝ) (i : A) (j : B) :
    between U V (motion X T M t) i j =
      wave t (Real.log (y j)-Real.log (x i)) * between U V M i j := by
  rw [motion,complex_right U (phase_diag hy t),complex_left V (phase_diag hx (-t)),
    ← wave_diff]
  ring

theorem velocity_entry (hx : inFrame U X = realDiag x) (hy : inFrame V T = realDiag y)
    (M : Matrix A B ℂ) (i : A) (j : B) :
    between U V (velocity X T M) i j =
      ((Real.log (y j)-Real.log (x i) : ℝ):ℂ) * between U V M i j := by
  rw [velocity,between_sub,Matrix.sub_apply,between_right U (frame_cfc hy Real.log),
    between_left V (frame_cfc hx Real.log),Complex.ofReal_sub]
  ring

theorem error_entry (hx : inFrame U X = realDiag x) (hy : inFrame V T = realDiag y)
    (M : Matrix A B ℂ) (t : ℝ) (i : A) (j : B) :
    between U V (error X T M t) i j =
      (wave t (Real.log (y j)-Real.log (x i))-1-Complex.I *
       ((t*(Real.log (y j)-Real.log (x i)) : ℝ):ℂ)) * between U V M i j := by
  have hs (z : ℂ) (Z : Matrix A B ℂ) : between U V (z • Z) = z • between U V Z := by
    rw [between,Matrix.mul_smul,Matrix.smul_mul,between]
  rw [error,between_sub,between_sub,Matrix.sub_apply,Matrix.sub_apply,hs,
    Matrix.smul_apply,smul_eq_mul,motion_entry hx hy,velocity_entry hx hy,Complex.ofReal_mul]
  ring

end StrongAdditivity.Imaginary
