import StrongAdditivity.LogYoung
import StrongAdditivity.TraceDerivative
import StrongAdditivity.SpectralProjection

/-! # A dimension-independent comparison between two Hessians

Multiplication of a rectangular perturbation by `i` changes the Hermitian
part of its product with `Xᴴ` to the skew-Hermitian part times `i`.
-/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped ComplexOrder MatrixOrder

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]

def realPart (M : CMatrix A) := M + Mᴴ

theorem rotated_parts (U : BasisU A) (M : CMatrix A) (i j : A) :
    inFrame U (realPart (Complex.I • M)) i j =
      Complex.I * (inFrame U M i j - star (inFrame U M j i)) := by
  simp only [realPart, inFrame_add, inFrame_adjoint, inFrame_smul, Matrix.add_apply,
    Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul, star_mul', Complex.star_def,
    Complex.conj_I]
  ring

theorem hessian_pair (U : BasisU A) (d : A → ℝ) (hd : ∀ i, 0 < d i) (M : CMatrix A) :
    gHessian U d (realPart M) - gHessian U d (realPart (Complex.I • M)) ≤
      4 * spectralEnergy U d M := by
  let e := fun i j => Complex.normSq (inFrame U M i j) / d j
  have he : 4 * spectralEnergy U d M = ∑ i, ∑ j, 2 * (e i j + e j i) := by
    simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => e j i)]
    change 4 * spectralEnergy U d M =
      2 * (spectralEnergy U d M + spectralEnergy U d M)
    ring
  rw [he, gHessian, gHessian, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [rotated_parts]
  simp only [realPart, inFrame_add, inFrame_adjoint, Matrix.add_apply, Matrix.conjTranspose_apply]
  exact spectral_young _ _ (hd j) (hd i)

theorem gram_hessian_le (X G : Matrix A B ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    {U : BasisU A} {d : A → ℝ} (hs : inFrame U (X * Xᴴ + ε • (1 : CMatrix A)) = realDiag d)
    (hd : ∀ i, 0 < d i) :
    gHessian U d (realPart (G * Xᴴ)) -
      gHessian U d (realPart ((Complex.I • G) * Xᴴ)) ≤ 4 * hsSq G := by
  rw [Matrix.smul_mul]
  exact (hessian_pair U d hd _).trans
    (mul_le_mul_of_nonneg_left (spectralEnergy_le X G hε hs hd) (by norm_num))

end StrongAdditivity
