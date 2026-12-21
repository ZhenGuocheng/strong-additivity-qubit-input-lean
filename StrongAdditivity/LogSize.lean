import StrongAdditivity.LogOrder
import StrongAdditivity.LabelLifts
import StrongAdditivity.LinkInverse

/-! # Spectral bounds on logarithmic differences of comparable matrices -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A] {X Y L : CMatrix A} {t c : ℝ}

theorem log_upper (ht : 0 < t) (hx : X.PosDef) (h : t • X ≤ Y) :
    cfc Real.log X - cfc Real.log Y ≤ (-Real.log t) • (1 : CMatrix A) := by
  have hl := log_order (hx.smul ht) h
  rw [log_scale hx ht] at hl
  rw [neg_smul,sub_le_iff_le_add,← sub_eq_neg_add,le_sub_iff_add_le,add_comm]
  exact hl

theorem log_size (ht : 0 < t) (ht' : t ≤ 1) (hx : X.PosDef) (hy : Y.PosDef)
    (h₁ : t • X ≤ Y) (h₂ : t • Y ≤ X) :
    ‖cfc Real.log X - cfc Real.log Y‖ ≤ -Real.log t := by
  have he : (cfc Real.log X - cfc Real.log Y).IsHermitian :=
    IsSelfAdjoint.sub IsSelfAdjoint.cfc IsSelfAdjoint.cfc
  have hh := order_square (r := -Real.log t) he
    (neg_le.mp (by rw [neg_sub]; exact log_upper ht hy h₂)) (log_upper ht hx h₁)
  exact (gram_norm_le (sq_nonneg _) hh).trans_eq
    (Real.sqrt_sq (neg_nonneg.mpr (Real.log_nonpos ht.le ht')))

theorem abs_eig_le (h : L.IsHermitian) (he : ‖L‖ ≤ c) (i : A) :
    |h.eigenvalues i| ≤ c := by
  let U := h.eigenvectorUnitary
  have hl := inFrame_mono U (op_square he)
  unfold U at hl
  rw [inFrame_smul,inFrame_one,inFrame_mul,inFrame_adjoint,hermitian_frame h,
    realDiag_adjoint,realDiag_mul] at hl
  have ht := ((Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hl)).diag_nonneg (i := i)).1
  rw [Matrix.sub_apply,Complex.sub_re,Complex.zero_re,sub_nonneg,Matrix.smul_apply,
    Complex.smul_re,Matrix.one_apply_eq,Complex.one_re,smul_eq_mul,mul_one,realDiag,
    Matrix.diagonal_apply_eq,Complex.ofReal_re] at ht
  exact le_of_sq_le_sq (by rw [sq_abs,sq]; exact ht) ((norm_nonneg _).trans he)

end StrongAdditivity
