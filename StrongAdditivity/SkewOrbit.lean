import StrongAdditivity.Amplitude
import StrongAdditivity.RealPairing

/-! # Changing the phases in a skew-symmetric direction -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {A B H X Y D Z : RMat} {U : OBasis} {d : Fin 3 → ℝ}

/-- Strictly negative off-diagonal entries in the positive orthant of masses. -/
def NegativeOff (A : RMat) := ∀ i j, i ≠ j → A i j < 0

def orbit (A Z : RMat) (t : ℝ) : CMat :=
  Matrix.of fun i j => rotateAmp (A i j) (Z i j / A i j) t

def orbitSpeed (A Z : RMat) (t : ℝ) : CMat :=
  Matrix.of fun i j => rotateSpeed (A i j) (Z i j / A i j) t

def acceleration (A Z : RMat) : RMat := Matrix.of fun i j => -(Z i j)^2 / A i j

theorem orbit_zero (A Z : RMat) : orbit A Z 0 = toC A := by
  ext i j
  simp [orbit]

theorem orbit_deriv (A Z : RMat) (t : ℝ) :
    HasDerivAt (orbit A Z) (orbitSpeed A Z t) t :=
  matrixDeriv_iff.mpr fun _ _ => rotate_deriv _ _ _

theorem speed_zero (ha : NegativeOff A) (hz : Zᵀ = -Z) :
    orbitSpeed A Z 0 = Complex.I • toC Z := by
  ext i j
  simp only [orbitSpeed,Matrix.of_apply,rotateSpeed,rotate_zero,Matrix.smul_apply,
    smul_eq_mul,toC_apply]
  by_cases he : i = j
  · subst j
    simp [skew_trace hz]
  have hn : (A i j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha i j he).ne
  rw [Complex.ofReal_div]
  field_simp

theorem speed_deriv (ha : NegativeOff A) (hz : Zᵀ = -Z) :
    HasDerivAt (orbitSpeed A Z) (toC (acceleration A Z)) 0 := by
  apply matrixDeriv_iff.mpr
  intro i j
  have h := (rotate_deriv (A i j) (Z i j / A i j) 0).mul_const
    (Complex.I * ((Z i j / A i j : ℝ) : ℂ))
  have he : rotateSpeed (A i j) (Z i j / A i j) 0 = Complex.I * (Z i j : ℂ) :=
    congrArg (fun M : CMat => M i j) (speed_zero ha hz)
  rw [he,mul_mul_mul_comm,Complex.I_mul_I] at h
  convert h using 1
  · rfl
  simp only [toC_apply,acceleration,Matrix.of_apply,Complex.ofReal_div,Complex.ofReal_neg,
    Complex.ofReal_pow]
  ring

end Six

end StrongAdditivity
