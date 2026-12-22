import StrongAdditivity.SchurMass
import StrongAdditivity.ScaleCover

/-! # A summable translation-invariant bound on all cross-band integrals -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set

def edge (i : ℤ) := (5/4:ℝ)^i
def ratio := (4/5:ℝ) ^ (1/128:ℝ)
def decay (i j : ℤ) := ratio ^ (i-j).natAbs

theorem edge_pos (i : ℤ) : 0 < edge i := by unfold edge; positivity
theorem ratio_pos : 0 < ratio := by unfold ratio; positivity
theorem ratio_lt : ratio < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
theorem decay_pos (i j : ℤ) : 0 < decay i j := pow_pos ratio_pos _
theorem decay_comm (i j : ℤ) : decay i j = decay j i := by
  rw [decay,decay,← Int.natAbs_neg (i-j),neg_sub]

theorem edge_decay {i j : ℤ} (h : i ≤ j) :
    (edge i / edge j) ^ (1/128:ℝ) = decay i j := by
  rw [edge,edge,← zpow_sub₀ (by norm_num : (5/4:ℝ) ≠ 0),decay,ratio,
    ← Real.rpow_mul_natCast (by norm_num),mul_comm (1/128:ℝ),
    Real.rpow_natCast_mul (by norm_num)]
  congr 1
  conv_lhs => rw [show i-j = -((i-j).natAbs:ℤ) by omega]
  rw [_root_.zpow_neg,_root_.zpow_natCast,← inv_pow,show (5/4:ℝ)⁻¹ = 4/5 by norm_num]

theorem decay_mass (i j : ℤ) :
    IntegrableOn (fun z => profile (edge i) z * profile (edge j) z) (Ioi 0) ∧
    (∫ z in Ioi 0, profile (edge i) z * profile (edge j) z) ≤ 67 * decay i j := by
  wlog h : i ≤ j generalizing i j
  · simpa only [mul_comm (profile (edge j) _),decay_comm j i] using this j i (le_of_not_ge h)
  rw [← edge_decay h]
  exact profile_mass (edge_pos i) (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 5/4) h)

theorem decay_side {s : Finset ℤ} {i : ℤ}
    (h : Set.InjOn (fun j => (i-j).natAbs) ↑s) :
    ∑ j ∈ s, decay i j ≤ (1-ratio)⁻¹ := by
  unfold decay
  rw [← Finset.sum_image h,← tsum_geometric_of_lt_one ratio_pos.le ratio_lt]
  exact Summable.sum_le_tsum _ (fun _ _ => pow_nonneg ratio_pos.le _)
    (summable_geometric_of_lt_one ratio_pos.le ratio_lt)

theorem decay_row (s : Finset ℤ) (i : ℤ) :
    ∑ j ∈ s, decay i j ≤ 2 * (1-ratio)⁻¹ := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun j => j ≤ i),two_mul]
  apply add_le_add
  · apply decay_side
    intro j hj k hk h
    simp only [Finset.mem_coe,Finset.mem_filter] at hj hk
    dsimp only at h
    omega
  · apply decay_side
    intro j hj k hk h
    simp only [Finset.mem_coe,Finset.mem_filter] at hj hk
    dsimp only at h
    omega

end StrongAdditivity.IntegralProbe
