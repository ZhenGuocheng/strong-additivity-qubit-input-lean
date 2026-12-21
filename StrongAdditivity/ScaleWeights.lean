import StrongAdditivity.Regulation

/-! # The finite set of summands and its total weight -/

noncomputable section
namespace StrongAdditivity.Regulation
open Matrix QIT

abbrev Label (I : Type) := Option (Bool × ℕ × I)

variable {I : Type} [Fintype I] [DecidableEq I] (u : Regulation I)

def labels (I : Type) [Fintype I] [DecidableEq I] (N : ℕ) : Finset (Label I) :=
  insert none ((Finset.univ ×ˢ (Finset.range N ×ˢ (Finset.univ : Finset I))).map
    ⟨some,Option.some_injective _⟩)

theorem sum_labels (N : ℕ) (f : Label I → ℝ) :
    ∑ s ∈ labels I N, f s = f none +
      ((∑ k ∈ Finset.range N, ∑ i, f (some (true,k,i))) +
       (∑ k ∈ Finset.range N, ∑ i, f (some (false,k,i)))) := by
  rw [labels,Finset.sum_insert (by simp),Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk,Finset.sum_product,Fintype.sum_bool]

theorem mem_labels {k N : ℕ} (b : Bool) (i : I) :
    some (b,k,i) ∈ labels I N ↔ k < N := by
  simp [labels]

def coeffWeight : Label I → ℝ
  | none => 1
  | some (_,k,_) => u.ε * (u.q^k)⁻¹

omit [Fintype I] [DecidableEq I] in
theorem weight_pos (s : Label I) : 0 < u.coeffWeight s := by
  rcases s with _|⟨b,k,i⟩
  · exact zero_lt_one
  · exact mul_pos u.pos (inv_pos.mpr (pow_pos u.q_pos _))

omit [Fintype I] [DecidableEq I] in
theorem geom_inverse (N : ℕ) :
    ∑ k ∈ Finset.range N, (u.q^k)⁻¹ ≤ (1-u.q)⁻¹ * (u.q^N)⁻¹ := by
  have h : 0 < 1-u.q := sub_pos.mpr u.decay
  have he : (1-u.q)*(∑ k ∈ Finset.range N, (u.q^k)⁻¹) = u.q*((u.q^N)⁻¹ - 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ,mul_add,ih,pow_succ,mul_inv]
      have hp := u.q_pos.ne'
      field_simp
      ring
  rw [← div_eq_inv_mul,le_div_iff₀' h,he]
  have h₁ := pow_pos u.q_pos N
  linarith [u.q_pos,mul_nonneg (sub_pos.mpr u.decay).le (inv_pos.mpr h₁).le]

def weightBound := 1 + 2 * Fintype.card I * u.ε * (1-u.q)⁻¹

omit [DecidableEq I] in
theorem weightBound_pos : 0 < u.weightBound := by
  have h₁ := u.pos
  have h₂ := sub_pos.mpr u.decay
  unfold weightBound
  positivity

theorem total_weight_le (N : ℕ) :
    ∑ s ∈ labels I N, u.coeffWeight s ≤ u.weightBound * (u.q^N)⁻¹ := by
  have he : 1 ≤ (u.q^N)⁻¹ := (one_le_inv₀ (pow_pos u.q_pos N)).mpr
    (pow_le_one₀ u.q_pos.le u.decay.le)
  have h := mul_le_mul_of_nonneg_left (u.geom_inverse N)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) u.pos.le)
  rw [sum_labels,weightBound]
  simp only [coeffWeight,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  linarith only [he,h]

end StrongAdditivity.Regulation
