import StrongAdditivity.RealFrames

/-! # Changing real orthonormal coordinates -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {A B H X Y D Z : RMat} {U : OBasis} {d : Fin 3 → ℝ}

def inside (U : OBasis) (X : RMat) : RMat := (U : RMat)ᵀ * X * (U : RMat)
def outside (U : OBasis) (X : RMat) : RMat := (U : RMat) * X * (U : RMat)ᵀ

@[simp] theorem toC_inside (U : OBasis) (X : RMat) :
    toC (inside U X) = inFrame (basisC U) (toC X) := by
  simp only [inside,toC_mul,toC_transpose,inFrame,Matrix.star_eq_conjTranspose,basisC]

@[simp] theorem toC_outside (U : OBasis) (X : RMat) :
    toC (outside U X) = outFrame (basisC U) (toC X) := by
  simp only [outside,toC_mul,toC_transpose,outFrame,Matrix.star_eq_conjTranspose,basisC]

@[simp] theorem inside_outside (U : OBasis) (X : RMat) :
    inside U (outside U X) = X := toC_injective (by simp)

@[simp] theorem outside_inside (U : OBasis) (X : RMat) :
    outside U (inside U X) = X := toC_injective (by simp)

theorem inside_inj (U : OBasis) : Function.Injective (inside U) :=
  Function.LeftInverse.injective (outside_inside U)

@[simp] theorem inside_mul (U : OBasis) (X Y : RMat) :
    inside U (X*Y) = inside U X * inside U Y := toC_injective (by simp)

@[simp] theorem inside_add (U : OBasis) (X Y : RMat) :
    inside U (X+Y) = inside U X + inside U Y := toC_injective (by simp)

@[simp] theorem inside_sub (U : OBasis) (X Y : RMat) :
    inside U (X-Y) = inside U X - inside U Y := toC_injective (by simp)

@[simp] theorem inside_smul (U : OBasis) (r : ℝ) (X : RMat) :
    inside U (r • X) = r • inside U X := toC_injective (by simp)

@[simp] theorem inside_transpose (U : OBasis) (X : RMat) :
    inside U Xᵀ = (inside U X)ᵀ := toC_injective (by simp)

@[simp] theorem inside_neg (U : OBasis) (X : RMat) :
    inside U (-X) = -inside U X := by rw [inside,Matrix.mul_neg,Matrix.neg_mul]; rfl

@[simp] theorem inside_trace (U : OBasis) (X : RMat) : (inside U X).trace = X.trace := by
  rw [← toC_trace, toC_inside, inFrame_trace, toC_trace]

theorem c_frame (he : inside U A = diagonal d) :
    inFrame (basisC U) (toC A) = realDiag d := by rw [← toC_inside,he,toC_diag]

end Six

end StrongAdditivity
