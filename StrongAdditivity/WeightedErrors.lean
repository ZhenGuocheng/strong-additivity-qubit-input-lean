import StrongAdditivity.Stationary

/-! # Rapid errors after multiplication by the total weight bound -/

noncomputable section
namespace StrongAdditivity.DecayScale
open Filter Topology

def Negligible (s : DecayScale) (r f : ℕ → ℝ) : Prop := s.Fast fun j => f j / r j

variable {s : DecayScale} {r f g : ℕ → ℝ}

namespace Negligible

theorem zero (s : DecayScale) (r : ℕ → ℝ) : s.Negligible r (fun _ => 0) := by
  simpa only [Negligible,zero_div] using Fast.zero s

theorem mono (h : s.Negligible r f) (he : ∀ᶠ j in atTop, |g j| ≤ |f j|) :
    s.Negligible r g := by
  unfold Negligible at *
  apply h.mono
  filter_upwards [he] with j hj
  rw [abs_div,abs_div]
  exact div_le_div_of_nonneg_right hj (abs_nonneg _)

theorem of_bound (h : s.Negligible r f) (he : ∀ᶠ j in atTop, |g j| ≤ f j) :
    s.Negligible r g := h.mono (he.mono fun _ hj => hj.trans (le_abs_self _))

theorem add (h : s.Negligible r f) (hg : s.Negligible r g) :
    s.Negligible r (fun j => f j + g j) := by
  unfold Negligible at *
  simpa only [add_div] using h.add hg

theorem sub (h : s.Negligible r f) (hg : s.Negligible r g) :
    s.Negligible r (fun j => f j - g j) := by
  unfold Negligible at *
  simpa only [sub_div] using h.sub hg

theorem mul (h : s.Negligible r f) (hg : s.Moderate g) :
    s.Negligible r (fun j => f j * g j) := by
  unfold Negligible at *
  simpa only [div_mul_eq_mul_div] using h.mul_mod hg

theorem fast (h : s.Negligible r f) (hr : s.Moderate r) (hp : ∀ j, 0 < r j) :
    s.Fast f := by
  unfold Negligible at h
  simpa only [div_mul_cancel₀ _ (hp _).ne'] using h.mul_mod hr

theorem power (h : s.Fast r) {n : ℕ} (hn : 2 ≤ n) :
    s.Negligible r (fun j => r j ^ n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold Negligible
  apply (h.pow (by omega : 0 < k+1)).mono
  refine Eventually.of_forall fun j => ?_
  by_cases he : r j = 0
  · simp [he]
  change |r j ^ (2+k) / r j| ≤ _
  rw [show 2+k = k+1+1 by omega,pow_succ _ (k+1),mul_div_cancel_right₀ _ he]

theorem of_square (h : s.Negligible (fun j => r j ^ 2) (fun j => f j^2)) :
    s.Negligible r f := by
  unfold Negligible at *
  exact Fast.of_sq (by simpa only [div_pow] using h)

theorem power_sq (h : s.Fast r) {n : ℕ} (hn : 3 ≤ n) :
    s.Negligible (fun j => r j ^ 2) (fun j => r j ^ n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold Negligible
  apply (h.pow (by omega : 0 < k+1)).mono
  refine Eventually.of_forall fun j => ?_
  by_cases he : r j = 0
  · simp [he]
  change |r j ^ (3+k) / r j^2| ≤ _
  rw [show 3+k = k+1+2 by omega,pow_add,mul_div_cancel_right₀ _ (pow_ne_zero _ he)]

end Negligible

theorem Moderate.mul_negligible (h : s.Moderate f) (hg : s.Negligible r g) :
    s.Negligible r (fun j => f j * g j) := by
  simpa only [mul_comm] using hg.mul h

theorem Moderate.of_square (h : s.Moderate (fun j => f j ^ 2)) : s.Moderate f := by
  apply h.sqrt.of_bound
  exact Eventually.of_forall fun j => (Real.sqrt_sq_eq_abs _).symm.le

end StrongAdditivity.DecayScale
