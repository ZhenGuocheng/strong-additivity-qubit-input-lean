import StrongAdditivity.Mixture
import QIT.States.Geometry.FuchsVdG

/-! # A quadratic trace-distance estimate for paired ensembles -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

omit [DecidableEq I] in
theorem mixture_distance (w : Law I) (x y : I → State A) :
    (w.mix x).normalizedTraceDistance (w.mix y) ≤
      ∑ i, w i * (x i).normalizedTraceDistance (y i) := by
  let f (i : I) := w i • ((x i).matrix - (y i).matrix)
  have hf : (w.mix x).matrix - (w.mix y).matrix = ∑ i, f i := by
    simp only [Law.mix_matrix,f,smul_sub,Finset.sum_sub_distrib]
  simp only [State.normalizedTraceDistance,QIT.normalizedTraceDistance,
    traceNormDistance,hf]
  refine (mul_le_mul_of_nonneg_left (traceNorm_sum_le_sum_traceNorm Finset.univ f)
    (by norm_num : (0 : ℝ) ≤ 1/2)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm (w i)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he : f i = (w i : ℂ) • ((x i).matrix - (y i).matrix) := by
    ext a b
    simp [f,Complex.real_smul]
  rw [he]
  exact traceNorm_real_smul_le (w.nonneg i) _

omit [DecidableEq I] in
theorem mean_square (w : Law I) (f : I → ℝ) :
    (∑ i, w i * f i) ^ 2 ≤ ∑ i, w i * (f i)^2 := by
  let m := ∑ i, w i * f i
  have he := w.mean_mono (f := fun i => 2 * m * f i - m ^ 2)
    (g := fun i => f i ^ 2) (fun i _ => by nlinarith [sq_nonneg (f i - m)])
  simp only [mul_sub,Finset.sum_sub_distrib,Law.mean_const] at he
  have hs : ∑ i, w i * (2*m*f i) = 2*m*m := by
    simp_rw [show ∀ i, w i * (2*m*f i) = 2*m*(w i*f i) from fun i => by ring]
    rw [← Finset.mul_sum]
  rw [hs] at he
  change m^2 ≤ _
  linarith

omit [DecidableEq I] in
theorem mixture_sq (w : Law I) (x y : I → State A) :
    ((w.mix x).normalizedTraceDistance (w.mix y))^2 ≤
      ∑ i, w i * ((x i).normalizedTraceDistance (y i)) ^ 2 :=
  (pow_le_pow_left₀ (State.normalizedTraceDistance_nonneg _ _)
    (mixture_distance w x y) 2).trans (mean_square _ _)

end Preparation

end StrongAdditivity
