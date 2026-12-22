import StrongAdditivity.FastAverage

/-! # Choosing the cutoff width independently of the mixing scale -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open DecayScale

theorem wide_enough (s : DecayScale) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ j in atTop, 1 ≤ width s d j := by
  have he := s.limit.eventually (gt_mem_nhds (Real.exp_pos (-1)))
  filter_upwards [he] with j hj
  have hh : 1 ≤ Real.log ((s.x j)⁻¹) := by
    rw [Real.log_inv]
    linarith [Real.log_lt_log (s.pos j) hj,Real.log_exp (-1)]
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd) hh

theorem lost_factor (s : DecayScale) (k j : ℕ) :
    Real.exp ((1-width s (4*(k+1)) j)/4) =
      Real.exp (1/4) * (s.x j)^(k+1) := by
  rw [sub_div,Real.exp_sub,show width s (4*(k+1)) j / 4 = width s (k+1) j by
    simp only [width,Nat.cast_mul,Nat.cast_ofNat];ring,exp_width,inv_pow,div_inv_eq_mul]

theorem remove_windows {s : DecayScale} {f P : ℕ → ℝ} {g : ℕ → ℕ → ℝ}
    {a K : ℝ} (ha : 0 < a) (hP : s.Moderate P)
    (hg : ∀ d, 0 < d → s.Fast (g d))
    (h : ∀ d j, 1 ≤ width s d j →
      a * |f j| ≤ K * g d j + P j * Real.exp ((1-width s d j)/4) * 16) :
    s.Fast f := by
  have h₀ := (((hP.abs.mul (Moderate.const s (Real.exp (1/4)))).mul
    (Moderate.const s 16)).mul (Moderate.const s a⁻¹))
  apply fast_arbitrary h₀
  intro k
  let d := 4*(k+1)
  have hd : 0 < d := by unfold d; omega
  refine ⟨_,((Moderate.const s K).mul_fast (hg d hd)).mul_mod (Moderate.const s a⁻¹),?_⟩
  filter_upwards [wide_enough s hd] with j hj
  have hh := h d j hj
  rw [lost_factor] at hh
  have hm : P j * (Real.exp (1/4) * (s.x j)^(k+1)) ≤
      |P j| * (Real.exp (1/4) * (s.x j)^k) :=
    mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (s.pos j).le (s.small j) (Nat.le_succ _)) (Real.exp_pos _).le)
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg (s.pos j).le _)) (abs_nonneg _)
  have ht : a * |f j| ≤ K * g d j + |P j| * (Real.exp (1/4) * (s.x j)^k) * 16 := by
    linarith only [hh,hm]
  have hu := mul_le_mul_of_nonneg_left ht (inv_pos.mpr ha).le
  rw [inv_mul_cancel_left₀ ha.ne'] at hu
  apply hu.trans_eq
  ring

end StrongAdditivity.IntegralProbe
