import StrongAdditivity.DirectSum
import StrongAdditivity.BlochPlane

/-! # Spectrum of a Hermitian qubit with a complex off-diagonal entry -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

open QIT Matrix
open scoped ComplexOrder MatrixOrder

abbrev Mat := CMatrix (Fin 2)
def picture (M : Mat) : Q :=
  ((M 0 0).re + (M 1 1).re,2*‖M 0 1‖,(M 0 0).re - (M 1 1).re)

variable {M : Mat}

theorem picture_trace (h : M.IsHermitian) :
    massQ (picture M) = h.eigenvalues 0 + h.eigenvalues 1 := by
  have he := congrArg Complex.re h.trace_eq_sum_eigenvalues
  simpa only [trace,Fin.sum_univ_two,diag_apply,Complex.add_re,Complex.ofReal_re] using! he

theorem picture_det (h : M.IsHermitian) :
    (M 0 0).re * (M 1 1).re - ‖M 0 1‖^2 = h.eigenvalues 0 * h.eigenvalues 1 := by
  have h0 : ((M 0 0).re : ℂ) = M 0 0 := h.coe_re_apply_self 0
  have h1 : ((M 1 1).re : ℂ) = M 1 1 := h.coe_re_apply_self 1
  have h2 : star (M 0 1) = M 1 0 := h.apply 1 0
  have he := h.det_eq_prod_eigenvalues
  rw [det_fin_two,Fin.prod_univ_two,← h2,Complex.star_def,Complex.mul_conj] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_mul,h0,h1,← Complex.normSq_eq_norm_sq]
  exact he

theorem picture_rad (h : M.IsHermitian) :
    rad (picture M) = |h.eigenvalues 0 - h.eigenvalues 1| := by
  have h1 := picture_trace h
  have h2 := picture_det h
  have he : rad (picture M)^2 = (h.eigenvalues 0 - h.eigenvalues 1)^2 := by
    rw [rad_sq]
    have ht := congrArg (fun x : ℝ => x^2) h1
    simp only [massQ,off,diff,picture] at ht ⊢
    linear_combination ht - 4*h2
  exact (Real.sqrt_sq (rad_nn _)).symm.trans ((congrArg Real.sqrt he).trans (Real.sqrt_sq_eq_abs _))

theorem picture_values (h : M.IsHermitian) :
    (hi (picture M) = h.eigenvalues 0 ∧ lo (picture M) = h.eigenvalues 1) ∨
    (hi (picture M) = h.eigenvalues 1 ∧ lo (picture M) = h.eigenvalues 0) := by
  rw [hi,lo,picture_trace h,picture_rad h]
  rcases le_total (h.eigenvalues 1) (h.eigenvalues 0) with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)]
    left; constructor <;> ring
  · rw [abs_of_nonpos (sub_nonpos.mpr e)]
    right; constructor <;> ring

theorem g_picture (h : M.IsHermitian) :
    g M = phi (hi (picture M)) + phi (lo (picture M)) := by
  rw [g_spectral h,Fin.sum_univ_two]
  rcases picture_values h with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v]
  exact add_comm _ _

theorem cone_picture (h : M.PosSemidef) : cone (picture M) := by
  have he : 0 ≤ lo (picture M) := by
    rcases picture_values h.isHermitian with ⟨_,e⟩|⟨_,e⟩ <;> rw [e] <;> exact h.eigenvalues_nonneg _
  unfold cone
  unfold lo at he
  linarith

end StrongAdditivity.Bloch
