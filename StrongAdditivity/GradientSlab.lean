import StrongAdditivity.GradientResolvent

/-! # Testing the gradient between the reciprocal scales 1/R and 2/R -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X E T H : CMatrix A} {s r L : ℝ}
variable {z b t w : ℝ}

theorem slab_density (hs : 0 < s) :
    s ^ (-(1/64):ℝ) ≤ 4 * (s * density (2*s)) := by
  have he : s ^ (-(1/64):ℝ) = s * density s := by
    rw [density,mul_comm,← Real.rpow_add_one hs.ne']
    norm_num
  have hl : (2:ℝ)^(-2:ℝ) ≤ (2:ℝ)^(-1-1/64:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [Real.rpow_neg (by norm_num),Real.rpow_two] at hl
  rw [he,density,density,Real.mul_rpow (by norm_num) hs.le]
  nlinarith only [mul_le_mul_of_nonneg_right hl
    (mul_pos hs (Real.rpow_pos_of_pos hs (-1-1/64))).le]

theorem slab_log (hx : X.PosDef) (he : 0 ≤ E) {P : CMatrix A} (hp : 0 ≤ P)
    (hs : 0 < s) (hs' : 2*s ≤ 1) :
    s ^ (-(1/64):ℝ) * trPair P (logInc X (s • E)) ≤ 4 * trPair P (gradient X E) := by
  obtain ⟨hi,ht⟩ := gradient_half_pair hx he P
  have hn := smul_nonneg hs.le he
  have hl := trPair_nonneg hp (logInc_nonneg hx hn)
  have hm := slab_lower hi (fun t h => mul_nonneg (weight_pos h).le
    (trPair_nonneg hp (logInc_nonneg hx (smul_nonneg h.le he)))) hs.le
    (show s ≤ 2*s by linarith)
    (c := density (2*s) * trPair P (logInc X (s • E))) (by
      intro t h
      have ht' := hs.trans h.1
      rw [weight_left ⟨ht',h.2.trans hs'⟩]
      refine mul_le_mul (Real.rpow_le_rpow_of_nonpos ht' h.2 (by norm_num : (-1-1/64:ℝ) ≤ 0))
        (trPair_mono hp ?_) hl (density_pos ht').le
      exact sub_le_sub (log_order (hx.add_posSemidef (nonneg_iff_posSemidef.mp hn))
        (add_le_add le_rfl (smul_le_smul_of_nonneg_right h.1.le he))) le_rfl)
  rw [ht,show 2*s-s=s by ring] at hm
  refine (mul_le_mul_of_nonneg_right (slab_density hs) hl).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (by norm_num)

theorem tau_bound (hx : X.PosDef) (he : 0 ≤ E) {P : CMatrix A} (hp : 0 ≤ P)
    (hs : 0 < s) (hs' : 2*s ≤ 1) (h : gradient X E ≤ b • (1 : CMatrix A)) :
    s ^ (-(1/64):ℝ) * trPair P (logInc X (s • E)) ≤ 4 * b * P.trace.re := by
  have hh := (slab_log hx he hp hs hs').trans
    (mul_le_mul_of_nonneg_left (trPair_mono hp h) (by norm_num))
  rwa [trPair_smul,show trPair P 1 = P.trace.re by rw [trPair,Matrix.mul_one],← mul_assoc] at hh

end StrongAdditivity.IntegralProbe
