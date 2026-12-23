import StrongAdditivity.ContractionHolder

/-! # Uniform defect bound after rescaling the two contractions -/

noncomputable section
namespace StrongAdditivity.Imaginary
open QIT Matrix
open Frequency Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {X Y : CMatrix A} {U : BasisU A} {V : BasisU B} {s t r : ℝ}

variable {L : Matrix C A ℂ} {R : Matrix D B ℂ} {M N : Matrix A B ℂ}

def total (L : Matrix C A ℂ) (R : Matrix D B ℂ) (s : ℝ) (M : Matrix A B ℂ) :=
  gamma (s • (L * M * Rᴴ)) - s • (L * gamma M * Rᴴ)

omit [DecidableEq B] in
theorem total_difference (L : Matrix C A ℂ) (R : Matrix D B ℂ)
    (hs : 0 < s) (M N : Matrix A B ℂ) :
    total L R s M - total L R s N =
      s • ((both L R M - both L R N) + Real.log (s^2) • (L * (M-N) * Rᴴ)) := by
  rw [total,total,gamma_scale _ hs,gamma_scale _ hs,both,both,
    Matrix.mul_sub,Matrix.sub_mul]
  simp only [smul_add,smul_sub]
  abel

theorem scaled_bound (hl : Lᴴ*L ≤ 1) (hr : Rᴴ*R ≤ 1)
    (hs : 1 ≤ s) (ht : 0 < t) (ht' : t ≤ 1)
    (hm : HS M ≤ r) (hn : HS N ≤ 2*r) (hd : HS (M-N) ≤ t*r) :
    HS (total L R s M - total L R s N) ≤ 405*s^3*r*√t := by
  have h₀ : 0 < s := zero_lt_one.trans_le hs
  have h₁ : 1 ≤ s^2 := one_le_pow₀ hs
  have h₂ := (HS_nonneg _).trans hm
  have hz : |Real.log (s^2)| ≤ s^2 := by
    rw [abs_of_nonneg (Real.log_nonneg h₁)]
    exact (Real.log_le_sub_one_of_pos (sq_pos_of_pos h₀)).trans (by linarith)
  have hd' : HS (L * (M-N) * Rᴴ) ≤ r * √t := by
    refine (contraction_right hr _).trans ((contraction _ hl).trans (hd.trans ?_))
    rw [mul_comm t]
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by nlinarith)) h₂
  rw [total_difference L R h₀,HS_smul,abs_of_pos h₀]
  refine (mul_le_mul_of_nonneg_left (HS_add _ _) h₀.le).trans ?_
  rw [HS_smul]
  have hl' := mul_le_mul hz hd' (HS_nonneg _) (sq_nonneg _)
  have hc : 404*r*√t ≤ s^2 * (404*r*√t) := le_mul_of_one_le_left (by positivity) h₁
  refine (mul_le_mul_of_nonneg_left (add_le_add
    ((both_holder hl hr ht ht' hm hn hd).trans hc) hl') h₀.le).trans ?_
  exact le_of_eq (by ring)

end StrongAdditivity.Imaginary
