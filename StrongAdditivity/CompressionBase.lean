import StrongAdditivity.ActiveSpace
import StrongAdditivity.KernelLink

/-! # Invertibility on the common positive spectral subspaces -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    {L R : ReferenceIsometry D A} {Y : CMatrix A}

theorem active_left (Y : CMatrix A) : active (Y*Yᴴ) * Y = Y := by
  have hh := (posSemidef_self_mul_conjTranspose Y).isHermitian
  have he := (gram_zero_iff Y _).mp (mul_ker hh)
  have h := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,(ker_herm hh).eq,conjTranspose_conjTranspose,conjTranspose_zero] at h
  rw [active,Matrix.sub_mul,Matrix.one_mul,h,sub_zero]

theorem active_right (Y : CMatrix A) : Y * active (Yᴴ*Y) = Y := by
  have he : Y * kerPart (Yᴴ*Y) = 0 := by
    have ht := (gram_zero_iff Yᴴ _).mp (mul_ker (posSemidef_self_mul_conjTranspose Yᴴ).isHermitian)
    rwa [conjTranspose_conjTranspose] at ht
  rw [active,Matrix.mul_sub,Matrix.mul_one,he,sub_zero]

theorem invertible_on_active {X : CMatrix A} (hx : X.IsHermitian)
    (hr : R.matrix * R.matrixᴴ = active X) :
    IsUnit (R.matrixᴴ * X * R.matrix) := by
  let V := cfc (fun t : ℝ => t⁻¹) X
  have he : (R.matrixᴴ * V * R.matrix) * (R.matrixᴴ * X * R.matrix) = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R.matrix R.matrixᴴ,hr,← Matrix.mul_assoc (active X),
      active_mul hx,← Matrix.mul_assoc V,show V * X = active X from active_inverse hx,
      ← hr,Matrix.mul_assoc R.matrix,R.isometry,Matrix.mul_one,R.isometry]
  exact isUnit_of_mul_isUnit_right (x := R.matrixᴴ * V * R.matrix) (he.symm ▸ isUnit_one)

theorem reduce_one (hl : L.matrix * L.matrixᴴ = active (Y*Yᴴ))
    (hr : R.matrix * R.matrixᴴ = active (Yᴴ*Y)) :
    L.matrix * (L.matrixᴴ * Y * R.matrix) * R.matrixᴴ = Y ∧
    IsUnit (L.matrixᴴ * Y * R.matrix) := by
  have h₁ : L.matrix * (L.matrixᴴ * Y) = Y := by
    rw [← Matrix.mul_assoc,hl,active_left]
  constructor
  · rw [← Matrix.mul_assoc L.matrix _ R.matrix,h₁,Matrix.mul_assoc,hr,active_right]
  apply isUnit_of_mul_isUnit_right (x := (L.matrixᴴ * Y * R.matrix)ᴴ)
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc L.matrixᴴ,← Matrix.mul_assoc L.matrix,h₁,
    ← Matrix.mul_assoc Yᴴ,← Matrix.mul_assoc]
  exact invertible_on_active (posSemidef_conjTranspose_mul_self Y).isHermitian hr

end StrongAdditivity.IntegralProbe
