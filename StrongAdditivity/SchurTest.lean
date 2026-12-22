import StrongAdditivity.SchurSeries

/-! # Schur test for the scalar matrix of cross-band bounds -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {s : Finset ℤ} {x : ℤ → ℝ}

def schurConst := 67 * (2 * (1-ratio)⁻¹)

theorem schurConst_pos : 0 < schurConst := by
  have := ratio_lt
  unfold schurConst
  positivity

theorem schur_scalar (s : Finset ℤ) (x : ℤ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, decay i j * (x i * x j)) ≤
    2 * (1-ratio)⁻¹ * ∑ i ∈ s, x i ^ 2 := by
  have h₁ : (∑ i ∈ s, ∑ j ∈ s, decay i j * x i ^ 2) ≤
      2 * (1-ratio)⁻¹ * ∑ i ∈ s, x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (decay_row s i) (sq_nonneg _)
  have h₂ : (∑ i ∈ s, ∑ j ∈ s, decay i j * x j ^ 2) ≤
      2 * (1-ratio)⁻¹ * ∑ i ∈ s, x i ^ 2 := by
    rw [Finset.sum_comm]
    exact le_trans (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
      le_of_eq (congrArg (· * x j ^ 2) (decay_comm i j))) h₁
  apply le_of_mul_le_mul_left _ zero_lt_two
  rw [two_mul (2 * _ * _)]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x i-x j)]) (decay_pos i j).le

theorem schur_integral (hx : ∀ i, 0 ≤ x i) (s : Finset ℤ) :
    IntegrableOn (fun z => (∑ i ∈ s, profile (edge i) z * x i) ^ 2) (Ioi 0) ∧
    (∫ z in Ioi 0, (∑ i ∈ s, profile (edge i) z * x i) ^ 2) ≤
      schurConst * ∑ i ∈ s, x i ^ 2 := by
  let f := fun (i j : ℤ) z => profile (edge i) z * profile (edge j) z * (x i * x j)
  have hi (i j : ℤ) : IntegrableOn (f i j) (Ioi 0) :=
    (decay_mass i j).1.mul_const _
  have hj (i : ℤ) : IntegrableOn (fun z => ∑ j ∈ s, f i j z) (Ioi 0) :=
    integrable_finsetSum _ fun j _ => hi i j
  have he : (fun z => (∑ i ∈ s, profile (edge i) z * x i) ^ 2) =
      fun z => ∑ i ∈ s, ∑ j ∈ s, f i j z := by
    ext z
    rw [sq,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hj i),?_⟩
  rw [schurConst,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (schur_scalar s x) (by norm_num : (0:ℝ) ≤ 67))
  rw [integral_finsetSum _ (fun i _ => hj i),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j),Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold f
  rw [integral_mul_const,← mul_assoc 67]
  exact mul_le_mul_of_nonneg_right (decay_mass i j).2 (mul_nonneg (hx i) (hx j))

end StrongAdditivity.IntegralProbe
