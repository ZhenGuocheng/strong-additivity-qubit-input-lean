import StrongAdditivity.Samples

/-! # Embedding an arbitrary comparison scale into the geometric sequence -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I : Type} (u : Regulation I) {r : ℝ} {j n : ℕ}

/-- With r = 1/M, the comparison is imposed at r². -/
def threshold (u : Regulation I) (j : ℕ) := min (u.p^(j+1)) (1/2)

def tolerance (r : ℝ) (j : ℕ) := r ^ (3 * (j+1))

theorem threshold_pos (j : ℕ) : 0 < threshold u j :=
  lt_min (pow_pos u.p_pos _) (by norm_num)

structure Bracket (u : Regulation I) (r : ℝ) (j n : ℕ) : Prop where
  pos : 0 < r
  small : r ≤ 1/2
  large : j ≤ n
  lower : r^3 ≤ u.p^n
  upper : u.p^n ≤ r^2

theorem bracket_exists (hr : 0 < r) (hr' : r ≤ threshold u j) :
    ∃ n, Bracket u r j n := by
  have hp := (le_min_iff.mp hr').1
  have hs := (le_min_iff.mp hr').2
  have ho : r ≤ 1 := by linarith
  have hu : r^2 ≤ r := pow_le_of_le_one hr.le ho (by decide)
  obtain ⟨k,hk,hl⟩ := exists_nat_pow_near_of_lt_one (pow_pos hr 2)
    (hu.trans ho) u.p_pos u.small
  refine ⟨k+1,hr,hs,?_,?_,hk.le⟩
  · by_contra! hn
    have he := pow_le_pow_of_le_one u.p_pos.le u.small.le (show k+1 ≤ j+1 by omega)
    exact hk.not_ge ((hu.trans hp).trans he)
  have he : r ≤ u.p := hp.trans
    (pow_le_of_le_one u.p_pos.le u.small.le (Nat.succ_ne_zero _))
  rw [pow_succ' r 2,pow_succ' u.p k]
  exact mul_le_mul he hl (sq_nonneg _) u.p_pos.le

variable {u} (h : Bracket u r j n)
include h

theorem Bracket.invert : u.p^n ≤ r :=
  h.upper.trans (pow_le_of_le_one h.pos.le (by linarith [h.small]) (by decide))

theorem Bracket.error : tolerance r j ≤ (u.p^n)^j := by
  rw [tolerance,pow_mul]
  apply le_trans _ (pow_le_pow_left₀ (pow_nonneg h.pos.le 3) h.lower j)
  exact pow_le_pow_of_le_one (pow_nonneg h.pos.le _) (pow_le_one₀ h.pos.le (by linarith [h.small]))
    (Nat.le_succ _)

theorem Bracket.half : tolerance r j ≤ 1/2 :=
  (pow_le_of_le_one h.pos.le (by linarith [h.small]) (by omega : 3*(j+1) ≠ 0)).trans h.small

end StrongAdditivity.IntegralProbe
