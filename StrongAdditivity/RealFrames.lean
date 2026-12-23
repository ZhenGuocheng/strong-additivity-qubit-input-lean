import StrongAdditivity.TraceDerivative

/-! # Real symmetric coordinates and their complexifications -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

abbrev RMat := Matrix (Fin 3) (Fin 3) ℝ
abbrev CMat := CMatrix (Fin 3)
abbrev OBasis := Matrix.unitaryGroup (Fin 3) ℝ

def toC (X : RMat) : CMat := X.map Complex.ofReal

variable {A B H X Y D Z : RMat} {U : OBasis} {d : Fin 3 → ℝ}

@[simp] theorem toC_apply (X : RMat) (i j) : toC X i j = (X i j : ℂ) := rfl

theorem toC_injective : Function.Injective toC := by
  intro X Y he
  ext i j
  exact Complex.ofReal_injective (congrArg (fun M : CMat => M i j) he)

@[simp] theorem toC_mul (X Y : RMat) : toC (X*Y) = toC X * toC Y := by
  ext i j
  simp [Matrix.mul_apply,Complex.ofReal_sum]

@[simp] theorem toC_one : toC 1 = 1 := by ext i j; by_cases h : i = j <;> simp [Matrix.one_apply,h]

@[simp] theorem toC_zero : toC 0 = 0 := by ext i j; simp

@[simp] theorem toC_add (X Y : RMat) : toC (X+Y) = toC X + toC Y := by
  ext i j; simp

@[simp] theorem toC_sub (X Y : RMat) : toC (X-Y) = toC X - toC Y := by
  ext i j; simp

@[simp] theorem toC_smul (r : ℝ) (X : RMat) : toC (r • X) = r • toC X := by
  ext i j
  simp [Complex.real_smul]

@[simp] theorem toC_transpose (X : RMat) : toC Xᵀ = (toC X)ᴴ := by
  ext i j
  simp

@[simp] theorem toC_diag (d : Fin 3 → ℝ) : toC (diagonal d) = realDiag d := by
  ext i j; by_cases h : i = j <;> simp [realDiag,h]

@[simp] theorem toC_trace (X : RMat) : (toC X).trace.re = X.trace := by
  simp [Matrix.trace,Complex.re_sum]

theorem toC_herm (h : Xᵀ = X) : (toC X).IsHermitian := by
  rw [Matrix.IsHermitian,← toC_transpose,h]

def basisC (U : OBasis) : BasisU (Fin 3) :=
  ⟨toC U,by
    constructor
    · rw [Matrix.star_eq_conjTranspose,← toC_transpose,← toC_mul]
      have h : (U : RMat)ᵀ * (U : RMat) = 1 := by simpa [Matrix.star_eq_conjTranspose] using U.2.1
      rw [h,toC_one]
    · rw [Matrix.star_eq_conjTranspose,← toC_transpose,← toC_mul]
      have h : (U : RMat) * (U : RMat)ᵀ = 1 := by simpa [Matrix.star_eq_conjTranspose] using U.2.2
      rw [h,toC_one]⟩

end Six

end StrongAdditivity
