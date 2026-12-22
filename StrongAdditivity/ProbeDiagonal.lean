import StrongAdditivity.ProbePinching

/-! # Diagonal blocks of the pinched probe Grams -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {A : Type} [Fintype A] [DecidableEq A]

theorem pinch_label_product (M : Bool → CMatrix A) (R : CMatrix Bool) :
    pinch (labelOp M * (R ⊗ₖ (1 : CMatrix A)) * (labelOp M)ᴴ) =
    labelOp (fun b => R b b • (M b * (M b)ᴴ)) := by
  rw [pinch_blocks]
  congr 1
  funext b
  ext i j
  rw [Matrix.of_apply,Matrix.mul_assoc,labelOp_apply]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,labelOp,Matrix.kroneckerMap_apply,Matrix.one_apply,
    ite_mul,mul_ite,Finset.mul_sum,mul_left_comm]
  cases b <;> simp

theorem pinch_gram (M : Bool → CMatrix A) (R : CMatrix Bool) :
    let V := labelOp M * (R ⊗ₖ (1 : CMatrix A))
    pinch (V * Vᴴ) = labelOp (fun b => (R*Rᴴ) b b • (M b * (M b)ᴴ)) := by
  dsimp only
  rw [conjTranspose_mul,conjTranspose_kronecker,conjTranspose_one,
    Matrix.mul_assoc,← Matrix.mul_assoc (R ⊗ₖ _),← Matrix.mul_kronecker_mul,Matrix.one_mul,
    ← Matrix.mul_assoc,pinch_label_product]

theorem trace_pinch (X : CMatrix (Bool × A)) : (pinch X).trace = X.trace := by
  rw [pinch_blocks]
  simp [Matrix.trace,labelOp]

omit [DecidableEq A] in
theorem unscale_entry (x t : ℝ) (Y : CMatrix A) :
    (x : ℂ) • ((t • Y) * (t • Y)ᴴ) = (x*t^2) • (Y*Yᴴ) := by
  rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    sq,mul_smul]
  ext i j
  simp [Complex.real_smul,mul_assoc]

theorem first_pinch (Y : Bool → CMatrix A) (z : Parameter) (R : CMatrix Bool)
    (q : Bool → ℝ) (h : ∀ b, (R*Rᴴ) b b = (q b : ℂ)) :
    let V := labelOp (fun b => amp z b • Y b) * (R ⊗ₖ (1:CMatrix A))
    pinch (V*Vᴴ) = labelOp (fun b => (q b * amp z b^2) • (Y b*(Y b)ᴴ)) := by
  dsimp only
  rw [pinch_gram]
  simp only [h,unscale_entry]


theorem phi_small {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 2) : |phi q| ≤ 2 := by
  rcases hq.eq_or_lt with he|hp
  · subst q; simp
  rw [abs_le]
  refine ⟨(by norm_num : (-2:ℝ) ≤ -1).trans (phi_floor hq),?_⟩
  unfold phi
  exact (mul_le_of_le_one_right hq (by linarith [Real.log_le_sub_one_of_pos hp])).trans hu

theorem pinched_gain (V : CMatrix (Bool × A)) (Y : Bool → CMatrix A) (q : Bool → ℝ)
    (hq : ∀ b, q b ∈ Set.Icc (0:ℝ) 2) (hy : ∀ b, hsSq (Y b) ≤ 1)
    (h : pinch (V*Vᴴ) = labelOp (fun b => q b • (Y b*(Y b)ᴴ))) :
    |G V - ∑ b, q b * G (Y b)| ≤ 8 := by
  have hp (b) := (posSemidef_self_mul_conjTranspose (Y b)).isHermitian
  have hg : g (pinch (V*Vᴴ)) =
      (∑ b, phi (q b) * hsSq (Y b)) + ∑ b, q b * G (Y b) := by
    rw [h,g_labels _ (fun b => (hp b).smul (show IsSelfAdjoint (q b) from rfl)),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => g_scale (hp b) _
  have ht : (V*Vᴴ).trace.re = ∑ b, q b * hsSq (Y b) := by
    rw [← trace_pinch,h]
    simp only [Matrix.trace,Complex.re_sum,Fintype.sum_prod_type,Matrix.diag_apply,labelOp,
      Matrix.of_apply,ite_true,Matrix.smul_apply,Complex.smul_re,smul_eq_mul,
      hsSq,Finset.mul_sum]
  have hu : |∑ b, phi (q b) * hsSq (Y b)| ≤ 4 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hl (b) : |phi (q b) * hsSq (Y b)| ≤ 2 := by
      rw [abs_mul,abs_of_nonneg (hsSq_nonneg _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hy b)).trans (phi_small (hq b).1 (hq b).2)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,show (2:ℝ)*2=4 by norm_num] using Finset.sum_le_sum (s := Finset.univ) (fun b _ => hl b)
  have hv : (V*Vᴴ).trace.re ≤ 4 := by
    rw [ht]
    have hl (b) := (mul_le_of_le_one_right (hq b).1 (hy b)).trans (hq b).2
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,show (2:ℝ)*2=4 by norm_num] using Finset.sum_le_sum (s := Finset.univ) (fun b _ => hl b)
  have hh := pinch_entropy (posSemidef_self_mul_conjTranspose V).nonneg
  have hz := mul_le_mul_of_nonneg_left hv (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  unfold G at *
  rw [abs_le]
  constructor <;> linarith only [hh.1,hh.2,hg,(abs_le.mp hu).1,(abs_le.mp hu).2,hz,hlog]

end StrongAdditivity.IntegralProbe
