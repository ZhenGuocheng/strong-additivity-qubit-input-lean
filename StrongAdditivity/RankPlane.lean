import StrongAdditivity.RankForms

/-! # The transverse plane in the alternating case -/

noncomputable section
namespace StrongAdditivity.RankSpace

variable {T : Type} [AddCommGroup T] [Module ℂ T]

structure Plane (x y : Form T) where
  p : T
  q : T
  xp : x p = 1
  yp : y p = 0
  xq : x q = 0
  yq : y q = 1

theorem has_plane (x y u v : Form T) (h : ∀ z, x z * u z + y z * v z = 0)
    {s t : T} (hn : x s * u t + y s * v t ≠ 0) : Nonempty (Plane x y) := by
  let d := x s * y t - x t * y s
  have hd : d ≠ 0 := by
    intro he
    unfold d at he
    have hp := h (s + t)
    simp only [map_add] at hp
    apply hn
    apply sq_eq_zero_iff.mp
    linear_combination (x s * u t + y s * v t) * (hp - h s - h t) +
      (u s * v t - u t * v s) * he - (x t * u t + y t * v t) * h s
  refine ⟨⟨d⁻¹ • (y t • s - y s • t), d⁻¹ • (x s • t - x t • s), ?_, ?_, ?_, ?_⟩⟩
  all_goals
    simp only [map_smul, map_sub, smul_eq_mul]
    field_simp
    unfold d
    ring

namespace Plane

variable {x y : Form T} (B : Plane x y)

theorem axial (u v : Form T) (h : ∀ z, x z * u z + y z * v z = 0) :
    ∀ z, u z = -v B.p * y z ∧ v z = v B.p * x z := by
  intro z
  have hp := h B.p
  have hq := h B.q
  have he := h (B.p + B.q)
  have ht := h (z + B.p)
  have ht' := h (z + B.q)
  simp only [map_add, B.xp, B.yp, B.xq, B.yq, one_mul, zero_mul, zero_add, add_zero]
    at hp hq he ht ht'
  rw [hp] at ht he
  rw [hq] at ht' he
  constructor
  · linear_combination ht - h z
  · linear_combination ht' - h z - x z * he

include B in
theorem invariant (a b c d : Form T)
    (h : ∀ z, x z * (-(a z * y z) + b z * x z) +
      y z * (-(c z * y z) + d z * x z) = 0) :
    ∃ w₀ w₁ : ℂ, ∀ z, b z = w₀ * y z ∧ c z = w₁ * x z ∧
      d z - a z = w₁ * y z - w₀ * x z := by
  have hp := h B.p
  have hq := h B.q
  simp only [B.xp, B.yp, B.xq, B.yq, mul_one, one_mul, zero_mul, mul_zero, zero_add, add_zero,
    neg_zero, neg_eq_zero] at hp hq
  let w₀ := a B.p - d B.p
  let w₁ := d B.q - a B.q
  have hb (z : T) : b z = w₀ * y z := by
    have he := h (z + B.p)
    have hf := h (z - B.p)
    simp only [map_add, map_sub, hp, B.xp, B.yp] at he hf
    unfold w₀
    linear_combination he / 2 + hf / 2 - h z
  have hc (z : T) : c z = w₁ * x z := by
    have he := h (z + B.q)
    have hf := h (z - B.q)
    simp only [map_add, map_sub, hq, B.xq, B.yq] at he hf
    unfold w₁
    linear_combination h z - he / 2 - hf / 2
  have hm := three_forms x y (d - a - w₁ • y + w₀ • x)
    (by rw [B.xp]; exact one_ne_zero : x B.p ≠ 0)
    (by rw [B.yq]; exact one_ne_zero : y B.q ≠ 0) (by
      intro z
      have hz := h z
      rw [hb, hc] at hz
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      linear_combination hz)
  refine ⟨w₀, w₁, fun z => ⟨hb z, hc z, ?_⟩⟩
  specialize hm z
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hm
  linear_combination hm

end Plane
end StrongAdditivity.RankSpace
