import StrongAdditivity.Criteria
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # A four-dimensional real space of Hermitian directions -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Module

def hermitianPlane : (Fin 4 → ℝ) →ₗ[ℝ] CMatrix (Fin 2) where
  toFun v := !![(v 0 : ℂ), (v 1 : ℂ) + v 2 * Complex.I;
                (v 1 : ℂ) - v 2 * Complex.I, (v 3 : ℂ)]
  map_add' u v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' r u := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring

theorem hermitianPlane_herm (v : Fin 4 → ℝ) : (hermitianPlane v).IsHermitian := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hermitianPlane]
  ring

theorem hermitianPlane_ne {v : Fin 4 → ℝ} (hv : v ≠ 0) : hermitianPlane v ≠ 0 := by
  intro h
  apply hv
  have h00 := congrArg (fun M : CMatrix (Fin 2) => (M 0 0).re) h
  have h01 := congrArg (fun M : CMatrix (Fin 2) => M 0 1) h
  have h11 := congrArg (fun M : CMatrix (Fin 2) => (M 1 1).re) h
  have hr := congrArg Complex.re h01
  have hi := congrArg Complex.im h01
  simp [hermitianPlane] at h00 h11 hr hi
  funext i
  fin_cases i <;> simp [h00, h11, hr, hi]

variable {A I : Type} [Fintype A] [DecidableEq A]

def pushMatrix (V : ReferenceIsometry (Fin 2) A) : CMatrix (Fin 2) →ₗ[ℝ] CMatrix A where
  toFun H := V.matrix * H * V.matrixᴴ
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem pushMatrix_ne (V : ReferenceIsometry (Fin 2) A) {H : CMatrix (Fin 2)}
    (h : H ≠ 0) : pushMatrix V H ≠ 0 := by
  intro he
  have hh := congrArg (fun M : CMatrix A => V.matrixᴴ * M * V.matrix) he
  change V.matrixᴴ * (V.matrix * H * V.matrixᴴ) * V.matrix = V.matrixᴴ * 0 * V.matrix at hh
  rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc, Matrix.mul_assoc, V.isometry,
    Matrix.mul_one, ← Matrix.mul_assoc, V.isometry, Matrix.one_mul] at hh
  exact h hh

theorem nonzero_direction [Fintype I] (L : CMatrix A →ₗ[ℝ] (I → ℝ))
    (hI : Fintype.card I ≤ 3) (V : ReferenceIsometry (Fin 2) A) :
    ∃ H : CMatrix (Fin 2), H.IsHermitian ∧ pushMatrix V H ≠ 0 ∧ L (pushMatrix V H) = 0 := by
  let f := L.comp ((pushMatrix V).comp hermitianPlane)
  have hk : f.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin]
    exact Nat.lt_succ_of_le hI)
  obtain ⟨v, he, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  exact ⟨_, hermitianPlane_herm v, pushMatrix_ne V (hermitianPlane_ne hv), he⟩

end StrongAdditivity
