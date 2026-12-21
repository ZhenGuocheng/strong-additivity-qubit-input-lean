import StrongAdditivity.RankForms

/-! # The case of a common row and column -/

noncomputable section
namespace StrongAdditivity.RankSpace
open Matrix

theorem left_line {r s θ η x y : ℂ} (h : θ*r+η*s = 1) (he : x*r+y*s = 0) :
    x = -s * (θ*y-η*x) ∧ y = r * (θ*y-η*x) := by
  constructor
  · linear_combination θ * he - x * h
  · linear_combination η * he - y * h

theorem right_line {r s θ η u v : ℂ} (h : θ*r+η*s = 1) (he : -s*u+r*v = 0) :
    u = r * (θ*u+η*v) ∧ v = s * (θ*u+η*v) := by
  constructor
  · linear_combination -η * he - u * h
  · linear_combination θ * he - v * h

theorem split_line {r s θ η : ℂ} (h : θ*r+η*s = 1) (u v : ℂ) :
    u = r * (θ*u+η*v) - η * (-s*u+r*v) ∧
    v = s * (θ*u+η*v) + θ * (-s*u+r*v) := by
  constructor
  · linear_combination -u * h
  · linear_combination -v * h

theorem line_identity {r s θ η a b c d x y u v : ℂ} (l m p q : ℂ)
    (h : θ*r+η*s = 1) (hx : x*r+y*s = 0) (hy : -s*u+r*v = 0)
    (ha : -s*(a*r+b*s)+r*(c*r+d*s) = 0) :
    l * (a*p + b*q + u) + m * (c*p + d*q + v) + x*p + y*q =
      (l*r + m*s) * ((θ*(a*r+b*s)+η*(c*r+d*s)) * (θ*p+η*q) + (θ*u+η*v)) +
      (l*(-a*η+b*θ)+m*(-c*η+d*θ)+(θ*y-η*x)) * (-s*p+r*q) := by
  obtain ⟨h₁,h₂⟩ := right_line h ha
  obtain ⟨h₃,h₄⟩ := right_line h hy
  obtain ⟨h₅,h₆⟩ := left_line h hx
  obtain ⟨h₇,h₈⟩ := split_line h p q
  linear_combination
    l * (θ*p+η*q) * h₁ + m * (θ*p+η*q) * h₂ +
    l * h₃ + m * h₄ + p * h₅ + q * h₆ +
    (l*a+m*c)*h₇ + (l*b+m*d)*h₈

variable {T I J : Type} [AddCommGroup T] [Module ℂ T]
namespace Chart

variable (R : Chart T I J)

def Separated := ∀ i j z w, R.x i z * R.u j w + R.y i z * R.v j w = 0

theorem separated_cross (h : R.Separated)
    (l m : I → ℂ) (p q : J → ℂ)
    {i : I} {j : J} {z w : T} (hx : R.x i z ≠ 0 ∨ R.y i z ≠ 0)
    (hu : R.u j w ≠ 0 ∨ R.v j w ≠ 0) :
    Cross (R.array l m p q) := by
  let r := R.u j w
  let s := R.v j w
  obtain ⟨θ,η,he⟩ : ∃ θ η : ℂ, θ*r+η*s = 1 := by
    rcases hu with hu | hv
    · exact ⟨r⁻¹,0, by rw [inv_mul_cancel₀ (show r ≠ 0 from hu), zero_mul, add_zero]⟩
    · exact ⟨0,s⁻¹, by rw [inv_mul_cancel₀ (show s ≠ 0 from hv), zero_mul, zero_add]⟩
  let β := θ • R.y i - η • R.x i
  let γ := θ • R.u j + η • R.v j
  have hl (t : T) : R.x i t = -s * β t ∧ R.y i t = r * β t :=
    left_line he (h i j t w)
  have hb : β z ≠ 0 := by
    intro h₀
    have hh := hl z
    rw [h₀, mul_zero, mul_zero] at hh
    exact hx.elim (fun hc => hc hh.1) (fun hc => hc hh.2)
  have hg : γ w ≠ 0 := by
    change θ*r+η*s ≠ 0
    rw [he]
    exact one_ne_zero
  have hu' (k : J) (t : T) : -s*R.u k t+r*R.v k t = 0 := by
    apply (mul_eq_zero.mp (show β z * _ = 0 from ?_)).resolve_left hb
    have hh := h i k z t
    rw [(hl z).1, (hl z).2] at hh
    linear_combination hh
  let τ : Form T := (-s) • (r • R.a + s • R.b) + r • (r • R.c + s • R.d)
  have hτ : ∀ t, τ t = 0 := by
    apply three_forms β γ τ hb hg
    intro t
    have hd := R.cubic i j t
    have hr : R.u j t = r * γ t ∧ R.v j t = s * γ t :=
      right_line he (hu' j t)
    rw [(hl t).1, (hl t).2, hr.1, hr.2] at hd
    simp only [τ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination hd
  refine ⟨fun k => l k * r + m k * s, fun k => -s * p k + r * q k, fun t => ⟨
    fun k => l k * (-R.a t * η + R.b t * θ) + m k * (-R.c t * η + R.d t * θ) +
      (θ * R.y k t - η * R.x k t),
    fun k => (θ*(R.a t*r+R.b t*s)+η*(R.c t*r+R.d t*s)) * (θ*p k+η*q k) +
      (θ*R.u k t+η*R.v k t), fun k n => ?_⟩⟩
  have ha : -s*(R.a t*r+R.b t*s)+r*(R.c t*r+R.d t*s) = 0 := by
    specialize hτ t
    simp only [τ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hτ
    linear_combination hτ
  exact line_identity _ _ _ _ he (h k j t w) (hu' n t) ha

end Chart
end StrongAdditivity.RankSpace
