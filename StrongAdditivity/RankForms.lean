import StrongAdditivity.Support

/-! # Linear forms in the classification of spaces of upper rank two -/

noncomputable section
namespace StrongAdditivity.RankSpace
open Matrix

abbrev Form (T : Type) [AddCommGroup T] [Module ℂ T] := T →ₗ[ℂ] ℂ

variable {T : Type} [AddCommGroup T] [Module ℂ T]

theorem three_forms (a b c : Form T) {s t : T} (ha : a s ≠ 0) (hb : b t ≠ 0)
    (h : ∀ z, a z * b z * c z = 0) : ∀ z, c z = 0 := by
  obtain ⟨v, h₁, h₂⟩ : ∃ v, a v ≠ 0 ∧ b v ≠ 0 := by
    by_cases h₁ : a t = 0
    · by_cases h₂ : b s = 0
      · exact ⟨s + t, by simpa [h₁] using ha, by simpa [h₂] using hb⟩
      exact ⟨s, ha, h₂⟩
    exact ⟨t, h₁, hb⟩
  have hv := (mul_eq_zero.mp (h v)).resolve_left (mul_ne_zero h₁ h₂)
  intro z
  have hp := h (z + v)
  have hm := h (z - v)
  simp only [map_add, map_sub, hv, add_zero, sub_zero] at hp hm
  apply (mul_eq_zero.mp (show (a v * b v) * c z = 0 from ?_)).resolve_left (mul_ne_zero h₁ h₂)
  linear_combination hp / 2 + hm / 2 - h z

/-- Four linear entries of the pivot and the two transverse pairs at each
row and column. The last two equations are coefficients of a cubic minor. -/
structure Chart (T I J : Type) [AddCommGroup T] [Module ℂ T] where
  a : Form T
  b : Form T
  c : Form T
  d : Form T
  x : I → Form T
  y : I → Form T
  u : J → Form T
  v : J → Form T
  orth : ∀ i j z, x i z * u j z + y i z * v j z = 0
  cubic : ∀ i j z, x i z * (a z * u j z + b z * v j z) +
    y i z * (c z * u j z + d z * v j z) = 0

variable {I J : Type}

namespace Chart

variable (R : Chart T I J)

theorem polar (i : I) (j : J) (z w : T) :
    R.x i z * R.u j w + R.y i z * R.v j w +
      (R.x i w * R.u j z + R.y i w * R.v j z) = 0 := by
  have hp := R.orth i j (z + w)
  simp only [map_add] at hp
  linear_combination hp - R.orth i j z - R.orth i j w

def array (l m : I → ℂ) (r s : J → ℂ) (z : T) : Matrix I J ℂ :=
  Matrix.of fun i j =>
    l i * (R.a z * r j + R.b z * s j + R.u j z) +
    m i * (R.c z * r j + R.d z * s j + R.v j z) +
    R.x i z * r j + R.y i z * s j

end Chart

/-- Four possible support shapes. The matrices in the last alternative
are arbitrary congruence factors at this stage. -/
def LeftTwo (M : T → Matrix I J ℂ) :=
  ∃ l m : I → ℂ, ∀ z, ∃ r s : J → ℂ, ∀ i j, M z i j = l i * r j + m i * s j

def RightTwo (M : T → Matrix I J ℂ) :=
  ∃ r s : J → ℂ, ∀ z, ∃ l m : I → ℂ, ∀ i j, M z i j = l i * r j + m i * s j

def Cross (M : T → Matrix I J ℂ) :=
  ∃ (l : I → ℂ) (r : J → ℂ), ∀ z, ∃ (m : I → ℂ) (s : J → ℂ), ∀ i j,
    M z i j = l i * s j + m i * r j

def Alternating (M : T → Matrix I J ℂ) :=
  ∃ (P : Matrix I (Fin 3) ℂ) (Q : Matrix J (Fin 3) ℂ), ∀ z,
    ∃ H : Matrix (Fin 3) (Fin 3) ℂ, Hᵀ = -H ∧ M z = P * H * Qᵀ

def Classified (M : T → Matrix I J ℂ) :=
  LeftTwo M ∨ RightTwo M ∨ Cross M ∨ Alternating M

end StrongAdditivity.RankSpace
