import StrongAdditivity.Stationary
import StrongAdditivity.TrialWindow

/-! # Bounds at the relative scale of a finite cutoff -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT Filter Topology

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}

namespace DecayScale
variable {s : DecayScale} {f g : ℕ → ℝ}

theorem Moderate.le_inv_fast (hm : s.Moderate f) (hg : s.Fast g) (hp : ∀ j, 0 < g j) :
    ∀ᶠ j in atTop, f j ≤ (g j)⁻¹ := by
  filter_upwards [(hm.mul_fast hg) 0] with j hj
  rw [pow_zero] at hj
  rw [← one_div,le_div_iff₀ (hp j)]
  exact (le_abs_self _).trans hj

theorem Moderate.natExponent {p : ℝ} (hp : 0 < p) (hp' : p < 1) (k : ℕ → ℕ)
    (h : ∀ j, s.x j = p^(k j)) : s.Moderate (fun j => (k j : ℝ)) := by
  have ha := neg_pos.mpr (Real.log_neg hp hp')
  apply ((Moderate.const s (-Real.log p)⁻¹).mul (Moderate.inv_scale s)).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _),← div_eq_inv_mul,le_div_iff₀ ha]
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr (s.pos j))
  rw [Real.log_inv,h j,Real.log_pow] at he
  rw [h j]
  linarith

end DecayScale

namespace Regulation.Samples.Cut
variable (d : w.Cut)

def rate (j : ℕ) := u.q^(d.k j)

theorem pos (j : ℕ) : 0 < d.rate j := pow_pos u.q_pos _

theorem small (j : ℕ) : d.rate j ≤ 1 := pow_le_one₀ u.q_pos.le u.decay.le

theorem fast_rate : w.scale.Fast d.rate := d.fast

theorem window_pos (j : ℕ) : 0 ≤ window (d.rate j) := window_nonneg (d.pos j) (d.small j)

theorem moderate_k : w.scale.Moderate (fun j => (d.k j : ℝ)) := by
  have hn := DecayScale.Moderate.natExponent (s := w.scale) u.p_pos u.small
    (fun j => (w j).n) (fun _ => rfl)
  apply (hn.mul hn).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (d.le j).trans (Nat.mul_le_mul_left _ (w j).large)

theorem moderate_window : w.scale.Moderate (fun j => window (d.rate j)) := by
  simp only [window,rate,Real.log_pow]
  exact ((DecayScale.Moderate.const _ 6).mul
    (d.moderate_k.mul (DecayScale.Moderate.const _ (Real.log u.q)))).neg

theorem eventually_small : ∀ᶠ j in atTop, d.rate j ^ 20 ≤ 1/6 :=
  ((d.fast_rate.pow (by decide : 0 < 20)).tendsto.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/6))).mono fun _ hh => le_of_lt hh

end Regulation.Samples.Cut
end StrongAdditivity
