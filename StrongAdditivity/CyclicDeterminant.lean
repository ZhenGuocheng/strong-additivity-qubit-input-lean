import StrongAdditivity.Frame

/-! # The two cyclic products in a three-dimensional determinant -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {X Y : CMatrix (Fin 3)} {i j : Fin 3}

def cyclicProduct (X : CMatrix (Fin 3)) := X 0 1 * X 1 2 * X 2 0

theorem det_expand (h : X.IsHermitian) :
    X.det = X 0 0 * X 1 1 * X 2 2 - X 0 0 * (X 1 2 * X 2 1) -
      X 1 1 * (X 2 0 * X 0 2) - X 2 2 * (X 0 1 * X 1 0) +
      cyclicProduct X + star (cyclicProduct X) := by
  rw [Matrix.det_fin_three,cyclicProduct]
  simp only [star_mul,h.apply]
  ring

/-- The real matrix on the left has the same diagonal, and each
off-diagonal entry is the negative modulus of the one on the right. -/
structure OffDiagonal (X Y : CMatrix (Fin 3)) : Prop where
  left : X.IsHermitian
  right : Y.IsHermitian
  diag : ∀ i, X i i = Y i i
  off : ∀ i j, i ≠ j → X i j = -(‖Y i j‖ : ℂ)

namespace OffDiagonal
variable (h : OffDiagonal X Y)
include h

theorem norm_eq (i j) : ‖X i j‖ = ‖Y i j‖ := by
  by_cases he : i = j
  · subst j
    rw [h.diag]
  simp [h.off i j he]

theorem paired (i j) : X i j * X j i = Y i j * Y j i := by
  rw [← h.left.apply j i,← h.right.apply j i]
  simp only [Complex.star_def,Complex.mul_conj,← Complex.sq_norm,h.norm_eq]

theorem trace_eq : X.trace = Y.trace := by simp [Matrix.trace,h.diag]

theorem shift (t : ℝ) : OffDiagonal (X + t • (1 : CMatrix (Fin 3))) (Y + t • 1) := by
  refine ⟨h.left.add (isHermitian_one.smul (show IsSelfAdjoint t from rfl)),h.right.add (isHermitian_one.smul (show IsSelfAdjoint t from rfl)),?_,?_⟩
  · intro i
    simp only [Matrix.add_apply,h.diag]
  · intro i j hij
    simp [hij,h.off i j hij]

theorem cyclic_eq : cyclicProduct X = -(‖cyclicProduct Y‖ : ℂ) := by
  rw [cyclicProduct,cyclicProduct,h.off 0 1 (by decide),h.off 1 2 (by decide),
    h.off 2 0 (by decide),norm_mul,norm_mul]
  push_cast
  ring

theorem det_gap : Y.det.re - X.det.re = 2 * (cyclicProduct Y).re + 2 * ‖cyclicProduct Y‖ := by
  rw [det_expand h.left,det_expand h.right,h.cyclic_eq,h.diag,h.diag,h.diag,
    h.paired,h.paired,h.paired]
  simp only [Complex.add_re,Complex.sub_re,Complex.star_def,Complex.conj_re,Complex.neg_re,
    Complex.ofReal_re]
  ring

theorem det_le : X.det.re ≤ Y.det.re := by
  rw [← sub_nonneg,h.det_gap]
  linarith only [(neg_le_abs (cyclicProduct Y).re).trans (Complex.abs_re_le_norm _)]

end OffDiagonal

end Six

end StrongAdditivity
