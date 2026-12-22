import StrongAdditivity.FirstVariation
import StrongAdditivity.CutoffRates

/-! # Selecting the first-variation step at a given cutoff -/

noncomputable section
namespace StrongAdditivity.Regulation
open Filter Matrix QIT

theorem first_scale_bound {r A W H D g v : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hg : g ≤ A*r^63)
    (hv : r^32 * v ≤ g + W*r⁻¹*(r^32*√(r^32)*H) + (r^32)^2*D) :
    v ≤ (A + W*H + D)*r^15 := by
  have he : √(r^32) = r^16 := by
    rw [show 32 = 16*2 by decide, pow_mul,Real.sqrt_sq (by positivity)]
  rw [he] at hv
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr'
    (by decide : 47 ≤ 63)) ha
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr'
    (by decide : 47 ≤ 64)) hd
  have he' : W*r⁻¹*(r^32*r^16*H) = W*H*r^47 := by field_simp
  rw [he',← pow_mul] at hv
  apply le_of_mul_le_mul_left _ (pow_pos hr 32)
  apply hv.trans
  rw [show 32*2 = (64 : ℕ) by decide,mul_comm (r^64)]
  exact (add_le_add (add_le_add (hg.trans h₁) le_rfl) h₂).trans_eq (by ring)

variable {I B E : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I}
    (w : u.Samples K C) (hk : OrthogonalMap K (fun _ => 1))

namespace Samples

theorem first_rate (ho : w.Optimal) (hc : C.IsHermitian) (h : u.Separated) {k : ℕ → ℕ} {j : ℕ}
    (hl : k j ≤ (w j).n * j) (Z : I → CMatrix (w j).A) :
    |u.first hk C (k j) (w j).Y Z| ≤
      ((1 + 4*u.ε*u.penaltyFactor) + u.weightBound * gainError B (w j).Y Z +
        (costSize C + |u.optimum K C|) * tupleMass Z) * (u.q^(k j))^15 := by
  have hr := pow_pos u.q_pos (k j)
  have hr' := pow_le_one₀ u.q_pos.le u.decay.le (n := k j)
  have hp := u.penaltyFactor_pos
  have he := u.pos
  have hm := tupleMass_nonneg Z
  have hs := costSize_nonneg C
  have := nonempty_of_mass (by linarith [(w j).lower] : 0 < tupleMass (w j).Y)
  apply first_scale_bound hr hr' (by positivity) (by positivity) (w.gap_power ho h hl)
  exact u.first_abs hk hc _ _ _ (pow_nonneg hr.le _) (pow_le_one₀ hr.le hr')

end Samples
end StrongAdditivity.Regulation
