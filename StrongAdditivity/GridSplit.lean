import StrongAdditivity.GridMean

/-! # The exact separation probability for a uniformly shifted grid -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Set MeasureTheory
variable {x y t δ : ℝ}

def splitCell (x y t : ℝ) : ℝ := if ⌊x-t⌋ = ⌊y-t⌋ then 0 else 1

theorem split_far (h : 1 ≤ x-y) :
    splitCell x y = fun _ => 1 := by
  funext t
  have he : ⌊x-t⌋ ≠ ⌊y-t⌋ := by
    intro hh
    have hx := Int.lt_floor_add_one (x-t)
    rw [hh] at hx
    linarith only [hx,h,Int.floor_le (y-t)]
  simp [splitCell,he]

theorem split_close (hy : y ≤ x) (h : x-y ≤ 1) :
    splitCell x y = fun t => floorShift x t - floorShift y t := by
  funext t
  have hl : ⌊y-t⌋ ≤ ⌊x-t⌋ := Int.floor_mono (by linarith)
  have hh : ⌊x-t⌋ ≤ ⌊y-t⌋ + 1 := by
    rw [← Int.floor_add_one]
    exact Int.floor_mono (by linarith)
  unfold splitCell floorShift
  split
  · next he => rw [he,sub_self]
  · next he =>
    have hl' : ⌊x-t⌋ = ⌊y-t⌋ + 1 := by omega
    rw [hl',Int.cast_add,Int.cast_one]
    ring

theorem split_ordered (hy : y ≤ x) :
    Integrable (splitCell x y) offsetLaw ∧
      (∫ t, splitCell x y t ∂offsetLaw) = min 1 (x-y) := by
  rcases le_total 1 (x-y) with h|h
  · rw [split_far h,min_eq_left h]
    exact ⟨integrable_const _,by simp⟩
  · obtain ⟨hx,h₁⟩ := floorShift_mean x
    obtain ⟨hy',h₂⟩ := floorShift_mean y
    rw [split_close hy h,min_eq_right h]
    refine ⟨hx.sub hy',?_⟩
    rw [integral_sub hx hy',h₁,h₂]
    ring

theorem split_probability (x y : ℝ) :
    Integrable (splitCell x y) offsetLaw ∧
      (∫ t, splitCell x y t ∂offsetLaw) = min 1 |x-y| := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact split_ordered h
  · have he : splitCell x y = splitCell y x := by
      funext t
      simp only [splitCell,eq_comm]
    rw [he,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact split_ordered h

theorem grid_probability (hδ : 0 < δ) (x y : ℝ) :
    (∫ t, splitCell (x/δ) (y/δ) t ∂offsetLaw) = min 1 (δ⁻¹ * |x-y|) := by
  rw [(split_probability _ _).2,← sub_div,abs_div,abs_of_pos hδ,div_eq_inv_mul]

end StrongAdditivity
