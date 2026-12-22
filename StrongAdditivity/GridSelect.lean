import StrongAdditivity.GridCut
import StrongAdditivity.CutCauchy
import StrongAdditivity.WeightedGap

/-! # A common translation for all matrices with two estimates for its cost -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Frequency MeasureTheory Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A] {X Y : CMatrix A} {U : BasisU A}
    {d : A → ℝ} {t b : ℝ}
variable {δ x y : ℝ} {q : ℝ → ℤ → ℝ}

theorem grid_log_bound (hδ : 0 < δ) (hd : δ ≤ 1) (U : BasisU A) (d : A → ℝ)
    (q : ℝ → ℤ → ℝ) (X : CMatrix A) :
    (∫ t, gridError U d δ q X t ∂offsetLaw) ≤ δ⁻¹ * (HS X * √(logEnergy U d X)) := by
  rw [grid_expectation hδ]
  have hh := cut_cs (inFrame U X) (fun i j => min 1 |d i-d j|)
  simp only [capped_sq] at hh
  rw [HS_sqrt,hsSq_frame,← HS_sqrt] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hδ.le))
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (capped_cut hδ hd _) (Complex.normSq_nonneg _)

theorem grid_comm_bound (hδ : 0 < δ) (he : inFrame U Y = realDiag d)
    (q : ℝ → ℤ → ℝ) (X : CMatrix A) :
    (∫ t, gridError U d δ q X t ∂offsetLaw) ≤ δ⁻¹ * (HS X * HS (commMat Y X)) := by
  rw [grid_expectation hδ]
  have hh := cut_cs (inFrame U X) (fun i j => |d i-d j|)
  simp only [sq_abs,← comm_sq_frame U X he,Real.sqrt_sq (HS_nonneg _)] at hh
  rw [HS_sqrt,hsSq_frame,← HS_sqrt] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hδ.le))
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Complex.normSq_nonneg _)

theorem grid_select {I : Type} [Fintype I] (U : BasisU A) (d : A → ℝ) (δ : ℝ)
    (q : ℝ → ℤ → ℝ) (X : I → CMatrix A) :
    ∃ t ∈ Ico 0 1, ∀ i, gridError U d δ q (X i) t ≤
      ∑ k, ∫ s, gridError U d δ q (X k) s ∂offsetLaw := by
  have hh := fun k (_ : k ∈ Finset.univ) => grid_integrable U d δ q (X k)
  obtain ⟨t,ht,h⟩ := choose_translation (integrable_finsetSum _ hh)
  rw [integral_finsetSum _ hh] at h
  refine ⟨t,ht,fun i => le_trans ?_ h⟩
  exact Finset.single_le_sum (f := fun k => gridError U d δ q (X k) t)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

end StrongAdditivity
