import StrongAdditivity.BinAverage

/-! # One offset controls a finite family in Hilbert–Schmidt norm -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq A]
    {t : ℝ} {n : ℕ}

theorem offset_choice (ht : 0 < t) (hn : 0 < n) (d : A → ℝ) (Y : I → CMatrix A) :
    ∃ p : ℕ, ∀ i, hsSq (Y i - binMask (binLabels t n p d) (binLabels t n p d) (Y i)) ≤
      (t^2)⁻¹ * (∑ k, hsSq (commMat (realDiag d) (Y k))) +
      (n:ℝ)⁻¹ * (∑ k, hsSq (Y k)) := by
  let f (p : ℕ) (i : I) := hsSq (Y i - binMask (binLabels t n p d) (binLabels t n p d) (Y i))
  let b := (t^2)⁻¹ * (∑ k, hsSq (commMat (realDiag d) (Y k))) +
    (n:ℝ)⁻¹ * (∑ k, hsSq (Y k))
  have he : (∑ p ∈ Finset.range n, ∑ i, f p i) ≤ ∑ _p ∈ Finset.range n, b := by
    rw [Finset.sum_comm,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    refine (Finset.sum_le_sum (fun i _ => cut_sum ht n d (Y i))).trans_eq ?_
    have hp : (n:ℝ) ≠ 0 := by positivity
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    unfold b
    rw [mul_add,← mul_assoc,← mul_assoc (n:ℝ) (n:ℝ)⁻¹,mul_inv_cancel₀ hp,one_mul]
  obtain ⟨p,_,hp⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr hn.ne') he
  refine ⟨p,fun i => ?_⟩
  exact (Finset.single_le_sum (f := f p) (fun j _ => hsSq_nonneg _) (Finset.mem_univ i)).trans hp

theorem offset_size (ht : 0 < t) :
    ∃ n : ℕ, 0 < n ∧ (n:ℝ)⁻¹ ≤ √t ∧ (n:ℝ)*t ≤ √t+t := by
  have hs := Real.sqrt_pos.mpr ht
  let n := ⌈(√t)⁻¹⌉₊
  have hl : (√t)⁻¹ ≤ n := Nat.le_ceil _
  have hn := (inv_pos.mpr hs).trans_le hl
  refine ⟨n,by exact_mod_cast hn,?_,?_⟩
  · simpa only [inv_inv] using (inv_anti₀ (inv_pos.mpr hs) hl)
  · have he : (n:ℝ) < (√t)⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hx : (√t)⁻¹ * t = √t := by
      rw [inv_mul_eq_div,div_eq_iff hs.ne',← sq,Real.sq_sqrt ht.le]
    rw [← hx]
    exact (mul_le_mul_of_nonneg_right he.le ht.le).trans_eq (by ring)

end StrongAdditivity
