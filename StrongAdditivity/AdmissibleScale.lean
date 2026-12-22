import StrongAdditivity.MaximizerTail
import StrongAdditivity.TailScales

/-! # Simultaneous choice of the block-size gap and the comparison scale -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq A]
    {Y W Z H : I → CMatrix A} {δ t b : ℝ} {u : Regulation I}

def paramM (R : ℝ) := R ^ (1/2:ℝ)

theorem paramM_sq {R : ℝ} (hr : 0 ≤ R) : paramM R ^ 2 = R := by
  rw [paramM,← Real.sqrt_eq_rpow,Real.sq_sqrt hr]

structure RepairScale (u : Regulation I) (b : ℝ) (j n : ℕ) : Prop where
  large : j ≤ n
  small : 2 * u.p^n ≤ 1/2
  lower : 2 ≤ (u.p^n)⁻¹
  gap : Real.exp (-paramM ((u.p^n)⁻¹)) ≤ (u.p^n)^j
  tail : 4 * Fintype.card I * tailCost b ((u.p^n)⁻¹) ≤ ((u.p^n)^j) ^ 2

theorem admissible_exists (u : Regulation I) (hb : 0 < b) (j : ℕ) :
    ∃ n, RepairScale u b j n := by
  have h₁ := small_power u.p_pos u.small zero_lt_one 2 (by norm_num) 1 zero_le_one j
  have h₂ := small_power u.p_pos u.small (div_pos (by norm_num : (0:ℝ) < 4) (gradConst_pos hb))
    64 (by norm_num) (4 * Fintype.card I * integratingFactor (gradConst b) 2)
    (mul_nonneg (by positivity) (Real.exp_pos _).le) (j*2)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one u.p_pos.le u.small
  obtain ⟨n,hn,hl,hg,hc⟩ := ((eventually_ge_atTop j).and
    ((ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))).and (h₁.and h₂))).exists
  have hp := pow_pos u.p_pos n
  refine ⟨n,hn,by linarith,?_,?_,?_⟩
  · rw [le_inv_comm₀ (by norm_num) hp]
    linarith
  · simpa only [paramM,one_mul,neg_one_mul,Nat.cast_ofNat] using hg
  · rw [tailCost,← mul_assoc,← pow_mul]
    simpa only [Nat.cast_ofNat] using hc

end StrongAdditivity.IntegralProbe
