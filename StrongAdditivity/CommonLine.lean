import StrongAdditivity.UpperOneCross

/-! # Rank-one matrix spaces have a common left or right factor -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace RankSpace

def CommonLine {T I J : Type} (M : T → Matrix I J ℂ) : Prop :=
  ∃ l : I → ℂ, ∀ z, ∃ r : J → ℂ, M z = vecMulVec l r

variable {I J : Type} [Fintype J]

/-- Polarize the two-by-two minors at a fixed nonzero entry. -/
theorem upper_one_dichotomy (K : Submodule ℂ (I × J → ℂ)) (hu : UpperRankLE K 1) :
    CommonLine (supportMatrix K) ∨ CommonLine (fun z => (supportMatrix K z)ᵀ) := by
  let M := supportMatrix K
  by_cases hn : ∃ (x : K) (a : I) (b : J), M x a b ≠ 0
  case neg =>
    push Not at hn
    left
    refine ⟨0,fun z => ⟨0,?_⟩⟩
    ext i j
    simp [show supportMatrix K z i j = 0 from hn z i j]
  obtain ⟨x,a,b,hp⟩ := hn
  let L (z : K) (i : I) := M x a b * M z i b - M z a b * M x i b
  let R (z : K) (j : J) := M x a b * M z a j - M z a b * M x a j
  have hm (z : K) (i : I) (j : J) :
      M z a b * M z i j - M z a j * M z i b = 0 :=
    minor_zero (M := M z) (hu _ z.property) a i b j
  have mix (z : K) (i : I) (j : J) :
      M x a b * M z i j + M z a b * M x i j -
        M x a j * M z i b - M z a j * M x i b = 0 := by
    have h := hm (x+z) i j
    simp only [map_add,Matrix.add_apply] at h
    linear_combination h - hm x i j - hm z i j
  have hz (z : K) (i : I) (j : J) : L z i * R z j = 0 := by
    unfold L R
    linear_combination M x a b * M z a b * mix z i j - (M x a b)^2 * hm z i j -
      (M z a b)^2 * hm x i j
  by_cases hl : ∀ z i, L z i = 0
  · left
    refine ⟨fun i => M x i b,fun z => ⟨fun j => M z a j / M x a b,?_⟩⟩
    ext i j
    change M z i j = M x i b * (M z a j / M x a b)
    rw [← mul_div_assoc,eq_div_iff hp]
    apply mul_left_cancel₀ hp
    have h := hl z i
    unfold L at h
    linear_combination M x a b * mix z i j + M x a j * h - M z a b * hm x i j
  push Not at hl
  obtain ⟨w,i,hi⟩ := hl
  have hr (z : K) (j : J) : R z j = 0 := by
    by_contra hh
    have h₁ := (mul_eq_zero.mp (hz w i j)).resolve_left hi
    have h₂ := (mul_eq_zero.mp (hz z i j)).resolve_right hh
    have ha : L (w+z) i = L w i + L z i := by
      simp only [L,map_add,Matrix.add_apply]
      ring
    have hb : R (w+z) j = R w j + R z j := by
      simp only [R,map_add,Matrix.add_apply]
      ring
    have h := hz (w+z) i j
    rw [ha,hb,h₁,h₂,add_zero,zero_add] at h
    exact mul_ne_zero hi hh h
  right
  refine ⟨M x a,fun z => ⟨fun k => M z k b / M x a b,?_⟩⟩
  ext j k
  change M z k j = M x a j * (M z k b / M x a b)
  rw [← mul_div_assoc,eq_div_iff hp]
  apply mul_left_cancel₀ hp
  have h := hr z j
  unfold R at h
  linear_combination M x a b * mix z k j + M x k b * h - M z a b * hm x k j

end RankSpace

end StrongAdditivity
