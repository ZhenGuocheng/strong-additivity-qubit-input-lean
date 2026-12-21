import StrongAdditivity.DecayScale

/-! # Elementary comparison rules for sequences of errors -/

noncomputable section
namespace StrongAdditivity.DecayScale
open Filter Topology

variable {s : DecayScale} {f g : ℕ → ℝ}

theorem Fast.moderate (h : s.Fast f) : s.Moderate f := by
  refine ⟨0,?_⟩
  simpa only [pow_zero, inv_one] using h 0

theorem Fast.mul (h : s.Fast f) (hg : s.Fast g) : s.Fast (fun n => f n * g n) :=
  h.mul_mod hg.moderate

theorem Fast.abs (h : s.Fast f) : s.Fast (fun n => |f n|) :=
  h.mono (Eventually.of_forall fun _ => (abs_abs _).le)

theorem Fast.of_sq (h : s.Fast fun n => f n ^ 2) : s.Fast f := by
  intro k
  filter_upwards [h (k*2)] with n hn
  rw [pow_mul, abs_of_nonneg (sq_nonneg _)] at hn
  exact le_of_sq_le_sq (by rw [sq_abs]; exact hn) (pow_nonneg (s.pos n).le _)

theorem fast_shift (s : DecayScale) (b : ℕ → ℕ) (hb : Tendsto b atTop atTop) :
    s.Fast (fun n => s.x n ^ b n) := by
  intro k
  filter_upwards [hb.eventually (eventually_ge_atTop k)] with n hn
  rw [abs_of_nonneg (pow_nonneg (s.pos n).le _)]
  exact pow_le_pow_of_le_one (s.pos n).le (s.small n) hn

theorem Moderate.pow (h : s.Moderate f) (k : ℕ) : s.Moderate (fun n => f n ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (Moderate.const s 1)
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem Moderate.inv_scale (s : DecayScale) : s.Moderate (fun n => (s.x n)⁻¹) := by
  refine ⟨1,Eventually.of_forall fun n => ?_⟩
  rw [pow_one,abs_of_pos (inv_pos.mpr (s.pos n))]

theorem Moderate.neg (h : s.Moderate f) : s.Moderate (fun n => -f n) :=
  h.mono (Eventually.of_forall fun _ => (abs_neg _).le)

theorem Moderate.abs (h : s.Moderate f) : s.Moderate (fun n => |f n|) :=
  h.mono (Eventually.of_forall fun _ => (abs_abs _).le)

theorem Moderate.add (h : s.Moderate f) (hg : s.Moderate g) :
    s.Moderate (fun n => f n + g n) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := hg
  have h₀ := ((Moderate.const s 2).mul ((Moderate.inv_scale s).pow (k+l)))
  apply h₀.of_bound
  filter_upwards [hk,hl] with n hf hg
  rw [inv_pow,two_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (hf.trans (inv_anti₀ (pow_pos (s.pos n) _) (pow_le_pow_of_le_one
      (s.pos n).le (s.small n) (Nat.le_add_right k l))))
    (hg.trans (inv_anti₀ (pow_pos (s.pos n) _) (pow_le_pow_of_le_one
      (s.pos n).le (s.small n) (Nat.le_add_left l k)))))

theorem Moderate.sub (h : s.Moderate f) (hg : s.Moderate g) :
    s.Moderate (fun n => f n - g n) := by
  simpa only [sub_eq_add_neg] using h.add hg.neg

theorem Moderate.sqrt (h : s.Moderate f) : s.Moderate (fun n => √(f n)) := by
  apply (h.abs.add (Moderate.const s 1)).of_bound
  refine Eventually.of_forall fun n => ?_
  rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [le_abs_self (f n),abs_nonneg (f n)]⟩

end StrongAdditivity.DecayScale
