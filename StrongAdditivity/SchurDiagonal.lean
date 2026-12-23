import StrongAdditivity.SpectralCut

/-! # Diagonal resolvents on the two copies -/

noncomputable section
namespace StrongAdditivity.Shear
open QIT Matrix
open MeasureTheory Filter Topology Set
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A] {Z X Y : CMatrix A}
    {d : A → ℝ} {x y s t r b h z : ℝ}

def base (d : A → ℝ) (b z : ℝ) := realDiag (fun i => b^2*(d i)^2+z)

def invRoot (d : A → ℝ) (b z : ℝ) := realDiag (fun i => (√(b^2*(d i)^2+z))⁻¹)

variable (d b)

theorem base_eq (z : ℝ) : base d b z =
    b^2 • (realDiag d * realDiag d) + z • (1:CMatrix A) := by
  rw [base,realDiag_mul,realDiag_smul]
  ext i j
  by_cases h : i = j <;> simp [h,realDiag,Complex.real_smul,sq]

theorem inv_sq (hz : 0 < z) :
    invRoot d b z * invRoot d b z = realDiag (fun i => (b^2*(d i)^2+z)⁻¹) := by
  rw [invRoot,realDiag_mul]
  congr 1
  funext i
  rw [← sq,inv_pow,Real.sq_sqrt (by positivity)]

theorem inv_base (hz : 0 < z) :
    (invRoot d b z * invRoot d b z) * base d b z = 1 := by
  rw [inv_sq d b hz,base]
  exact realDiag_inv _ fun i => by positivity

theorem base_inv (hz : 0 < z) :
    base d b z * (invRoot d b z * invRoot d b z) = 1 :=
  mul_eq_one_comm.mp (inv_base d b hz)

theorem inv_base_inv (hz : 0 < z) :
    invRoot d b z * base d b z * invRoot d b z = 1 := by
  have hc : Commute (invRoot d b z) (base d b z) := by
    change _ * _ = _ * _
    rw [invRoot,base,realDiag_mul,realDiag_mul]
    congr 1
    funext i
    rw [mul_comm]
  rw [hc.eq,Matrix.mul_assoc,base_inv d b hz]

/-- The Schur complement subtracts the lower resolvent, leaving the factor z. -/
theorem residual (hz : 0 < z) :
    1 - b^2 • (realDiag d * (invRoot d b z * invRoot d b z) * realDiag d) =
      z • (invRoot d b z * invRoot d b z) := by
  rw [inv_sq d b hz,realDiag_mul,realDiag_mul,realDiag_smul,realDiag_smul]
  ext i j
  by_cases hij : i = j
  · subst j
    have h : 1-b^2*(d i*(b^2*(d i)^2+z)⁻¹*d i) = z*(b^2*(d i)^2+z)⁻¹ := by
      field_simp
      ring
    rw [Matrix.sub_apply,Matrix.one_apply_eq,realDiag,realDiag,diagonal_apply_eq,
      diagonal_apply_eq,← Complex.ofReal_one,← Complex.ofReal_sub,h]
  simp [realDiag,hij]

end StrongAdditivity.Shear
