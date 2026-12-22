import StrongAdditivity.LogSection

/-! # Alignment of the logarithm at the two ends of a pencil -/

noncomputable section
namespace StrongAdditivity.Reflection
open Polynomial Matrix Filter Topology
open scoped Matrix.Norms.Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Complex
open scoped ComplexOrder
variable {A B : Matrix ι ι ℂ}

theorem Cluster.rays (H : Cluster A B) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∀ v : ι → ℂ, v ≠ 0 → |w.re * ray B v| < H.radius := by
  have ht : Continuous (fun w : ℂ => |w.re| * cap B) :=
    continuous_re.abs.mul continuous_const
  filter_upwards [ht.continuousAt.eventually (gt_mem_nhds
    (show |(0 : ℂ).re| * cap B < H.radius by simpa using H.pos))] with w hw
  intro v hv
  rw [abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ray_le B hv) (abs_nonneg _)) hw

theorem center_ident {z x : ℂ} {r : ℝ} (hr : 0 < r) (hx : r < |x.re|)
    (hz : 0 ≤ z.im) (h0 : z ≠ 0) (hs : 0 ≤ x.re * (z*x).im) :
    center z x = (z^2 * sectionLog r x).re := by
  rw [center,far_exact hz h0 (abs_pos.mp (hr.trans hx)) hs,← sub_re,outside_section hx]
  congr 1
  ring

theorem center_lower {x : ℂ} {r : ℝ} (hr : 0 < r) (hx : r < |x.re|) :
    (1^2 * sectionLog r x).re ≤ center 1 x := by
  rw [center,one_mul,mul_one,one_pow,one_mul,outside_section hx]
  have h := near_lower (abs_pos.mp (hr.trans hx))
  rw [mul_add,add_re] at h
  linarith

theorem Cluster.far_sign (H : Cluster A B) (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∀ z : ℂ, z*w = 1 → 0 ≤ z.im →
      ∀ x ∈ spectrum ℂ (pencil A B w), H.radius < |x.re| → 0 ≤ x.re * (z*x).im := by
  filter_upwards [H.rays] with w hw
  intro z he hz x hx hu
  obtain ⟨v,hv,h⟩ := rayleigh ha hb hx
  have hi : (z*x).im = z.im * ray A v := by
    rw [h,mul_add,← mul_assoc,he]
    simp
  have hr : x.re = ray A v + w.re * ray B v := by rw [h]; simp
  have hbnd := abs_lt.mp (hw v hv)
  rw [hi,mul_left_comm]
  apply mul_nonneg hz
  rcases lt_abs.mp hu with h1|h1
  · exact mul_nonneg (H.pos.trans h1).le (by linarith)
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [H.pos]) (by linarith)

theorem Cluster.near_sign (H : Cluster A B) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ∀ᶠ w in 𝓝 (0 : ℂ), 0 ≤ w.im →
      ∀ x ∈ spectrum ℂ (pencil A B w), H.radius < |x.re| → 0 ≤ x.re * ((1 : ℂ)*x).im := by
  filter_upwards [H.rays] with w hw
  intro hg x hx hu
  rw [one_mul]
  apply mul_nonneg _ (positive_branch ha.isHermitian hb hg hx)
  obtain ⟨v,hv,h⟩ := rayleigh ha.isHermitian hb.isHermitian hx
  have hr : x.re = ray A v + w.re * ray B v := by rw [h]; simp
  have hbnd := abs_lt.mp (hw v hv)
  rcases lt_abs.mp hu with h1|h1
  · exact (H.pos.trans h1).le
  · linarith [ray_pos ha hv]

end StrongAdditivity.Reflection
