import StrongAdditivity.SquareFrame
import StrongAdditivity.RelativeRows
import StrongAdditivity.LabelLifts

/-! # Exponential moments for spectral coordinates from two different matrices -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A] {x y : A → ℝ} {Z : CMatrix A} {r : ℝ}

theorem mixed_positive_moment (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (hr : 0 < r) (h : Zᴴ * Z ≤ r • realDiag y) :
    ∑ i, ∑ j, Real.exp (Real.log (x i) - Real.log (y j)) * Complex.normSq (Z i j) ≤
      r * ∑ i, x i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh := mul_le_mul_of_nonneg_left (row_inverse_bound hy hr h i) (hx i).le
  rw [Finset.mul_sum,mul_comm (x i) r] at hh
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) hh
  rw [Real.exp_sub,Real.exp_log (hx i), Real.exp_log (hy j),div_eq_mul_inv,mul_assoc]

theorem mixed_moment (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (hr : 0 < r)
    (hl : Z * Zᴴ ≤ r • realDiag x) (hu : Zᴴ * Z ≤ r • realDiag y) :
    ∑ i, ∑ j, Real.exp |Real.log (x i) - Real.log (y j)| * Complex.normSq (Z i j) ≤
      r * ∑ i, x i + r * ∑ j, y j := by
  have hp := mixed_positive_moment hx hy hr hu
  have hn := mixed_positive_moment hy hx hr (Z := Zᴴ) (by rwa [conjTranspose_conjTranspose])
  rw [Finset.sum_comm] at hn
  simp only [Matrix.conjTranspose_apply,Complex.star_def,Complex.normSq_conj] at hn
  apply le_trans _ (add_le_add hp hn)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  rcases le_total 0 (Real.log (x i) - Real.log (y j)) with h|h
  · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h,neg_sub]; exact le_add_of_nonneg_left (Real.exp_pos _).le

variable {X Y L R : CMatrix A}

theorem transport_moment (F : SquareFrame Y) (G : SquareFrame X) (he : L * X = Y * R)
    (hr : 0 < r) (hl : ‖L‖ ≤ r) (hu : ‖R‖ ≤ r) :
    ∑ i, ∑ j, Real.exp |F.logs i - G.logs j| *
      Complex.normSq (mixed F.U G.V (L * X) i j) ≤ r^2 * hsSq Y + r^2 * hsSq X := by
  rw [← F.mass,← G.mass]
  apply mixed_moment (x := fun i => F.x i ^ 2) (y := fun i => G.x i ^ 2)
    (fun i => pow_pos (F.pos i) _) (fun i => pow_pos (G.pos i) _) (pow_pos hr 2)
  · rw [← mixed_adj,← mixed_mul,mixed_self,← F.gramL,← inFrame_smul,he]
    apply inFrame_mono
    have hh := conj_mono' ((gram_interchange _ (sq_nonneg r)).mpr (op_square hu)) Y
    rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at hh
    simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using hh
  · rw [← mixed_adj,← mixed_mul,mixed_self,← G.gramR,← inFrame_smul]
    apply inFrame_mono
    have hh := conj_mono (op_square hl) X
    rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at hh
    simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using hh

end StrongAdditivity
