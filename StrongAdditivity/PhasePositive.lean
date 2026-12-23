import StrongAdditivity.CyclicDeterminant

/-! # Entrywise moduli and positivity under arbitrary off-diagonal phases -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {X Y : CMatrix (Fin 3)} {i j : Fin 3}

namespace OffDiagonal
variable (h : OffDiagonal X Y)
include h

theorem entry (z : Fin 3 → ℂ) (i j) :
    (star (‖z i‖ : ℂ) * (X i j * (‖z j‖ : ℂ))).re ≤
      (star (z i) * (Y i j * z j)).re := by
  by_cases he : i = j
  · subst j
    rw [h.diag,mul_left_comm,mul_left_comm (star (z i)),Complex.star_def,
      Complex.conj_ofReal,← Complex.ofReal_mul,← sq,Complex.sq_norm,mul_comm ((starRingEnd ℂ) (z i)),Complex.mul_conj]
  have hz := neg_le_abs (star (z i) * (Y i j * z j)).re
  have h₁ := (Complex.abs_re_le_norm _).trans_eq
    (show ‖star (z i) * (Y i j * z j)‖ = ‖z i‖ * (‖Y i j‖ * ‖z j‖) by
      rw [norm_mul,norm_star,norm_mul])
  rw [h.off i j he,Complex.star_def,Complex.conj_ofReal,neg_mul,mul_neg,Complex.neg_re,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]
  exact neg_le.mp (hz.trans h₁)

theorem quadratic (z : Fin 3 → ℂ) :
    let v := fun i => (‖z i‖ : ℂ)
    (star v ⬝ᵥ X *ᵥ v).re ≤ (star z ⬝ᵥ Y *ᵥ z).re := by
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,Finset.mul_sum,Complex.re_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h.entry z i j

theorem positive (hx : X.PosDef) : Y.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos h.right
  intro z hz
  let v := fun i => (‖z i‖ : ℂ)
  have hv : v ≠ 0 := by
    intro he
    exact hz (funext fun i => by simpa [v] using congrFun he i)
  apply Complex.pos_iff.mpr
  refine ⟨(Complex.pos_iff.mp (hx.dotProduct_mulVec_pos hv)).1.trans_le (h.quadratic z),?_⟩
  have he : star (star z ⬝ᵥ Y *ᵥ z) = star z ⬝ᵥ Y *ᵥ z := by
    rw [← star_dotProduct,star_mulVec,h.right.eq,← dotProduct_mulVec]
  have hi := congrArg Complex.im he
  rw [Complex.star_def,Complex.conj_im] at hi
  linarith only [hi]

end OffDiagonal

end Six

end StrongAdditivity
