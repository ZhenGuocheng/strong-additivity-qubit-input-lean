import StrongAdditivity.OffsetBins
import StrongAdditivity.MaskNorm
import StrongAdditivity.CommutatorTrace

/-! # Counting the entries cut by a shifted spectral partition -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {t : ℝ} {n p : ℕ}

def cutEntry (t : ℝ) (n p : ℕ) (x y : ℝ) (z : ℂ) :=
  Complex.normSq (z - if binIndex t n p x = binIndex t n p y then z else 0)

theorem cutEntry_le (ht : 0 < t) (hp : p < n) (x y : ℝ) (z : ℂ) :
    cutEntry t n p x y z ≤ (t^2)⁻¹ * Complex.normSq (((x-y:ℝ):ℂ)*z) +
      if (max (logBin t x) (logBin t y) % (n:ℤ)).toNat = p then Complex.normSq z else 0 := by
  have hn := Complex.normSq_nonneg (((x-y:ℝ):ℂ)*z)
  have hz := Complex.normSq_nonneg z
  have h₀ : 0 ≤ (t^2)⁻¹ * Complex.normSq (((x-y:ℝ):ℂ)*z) := mul_nonneg (by positivity) hn
  rw [cutEntry]
  split
  · rw [sub_self,map_zero]
    exact add_nonneg h₀ (by split <;> first | exact hz | exact le_rfl)
  next he =>
    rw [sub_zero]
    rcases binIndex_split ht hp he with hg|hg
    · apply le_add_of_le_of_nonneg _ (by split <;> first | exact hz | exact le_rfl)
      rw [← div_eq_inv_mul,le_div_iff₀ (sq_pos_of_pos ht),Complex.normSq_mul,
        Complex.normSq_ofReal,← sq,mul_comm]
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ ht.le hg 2).trans_eq (sq_abs _)) hz
    · rw [ite_eq_left hg]
      exact le_add_of_nonneg_left h₀

theorem cutEntry_sum (ht : 0 < t) (n : ℕ) (x y : ℝ) (z : ℂ) :
    ∑ p ∈ Finset.range n, cutEntry t n p x y z ≤
      n * (t^2)⁻¹ * Complex.normSq (((x-y:ℝ):ℂ)*z) + Complex.normSq z := by
  refine (Finset.sum_le_sum (fun p hp => cutEntry_le ht (Finset.mem_range.mp hp) x y z)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,
    Finset.sum_ite_eq]
  exact add_le_add le_rfl (by split <;> first | exact le_rfl | exact Complex.normSq_nonneg _)

variable {A : Type} [Fintype A] [DecidableEq A]

def binLabels (t : ℝ) (n p : ℕ) (d : A → ℝ) := fun i => binIndex t n p (d i)

theorem cut_sum (ht : 0 < t) (n : ℕ) (d : A → ℝ) (X : CMatrix A) :
    ∑ p ∈ Finset.range n, hsSq (X - binMask (binLabels t n p d) (binLabels t n p d) X) ≤
      n * (t^2)⁻¹ * hsSq (commMat (realDiag d) X) + hsSq X := by
  simp only [hsSq_sum,commMat_diag,Finset.mul_sum,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => cutEntry_sum ht n (d i) (d j) (X i j)

end StrongAdditivity
