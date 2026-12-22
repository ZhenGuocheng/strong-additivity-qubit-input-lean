import StrongAdditivity.FrequencyScalar
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The mean of a floor function under a uniform translation -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Set MeasureTheory
variable {x y t δ : ℝ}

/-- The normalized offset is uniform on [0,1). -/
def offsetLaw : Measure ℝ := volume.restrict (Ico 0 1)

instance offset_probability : IsProbabilityMeasure offsetLaw := by
  constructor
  simp [offsetLaw,Real.volume_Ico]

theorem choose_translation {f : ℝ → ℝ} (h : Integrable f offsetLaw) :
    ∃ t ∈ Ico (0:ℝ) 1, f t ≤ ∫ s, f s ∂offsetLaw := by
  have he : offsetLaw (Ico 0 1)ᶜ = 0 := by simp [offsetLaw]
  obtain ⟨t,ht,hh⟩ := exists_notMem_null_le_integral h he
  exact ⟨t,not_not.mp ht,hh⟩

def floorShift (x t : ℝ) : ℝ := ⌊x-t⌋

theorem floorShift_eq (x : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
    floorShift x t = (⌊x⌋:ℝ) - (Ioo (Int.fract x) 1).indicator (fun _ => (1:ℝ)) t := by
  have h := Int.floor_le x
  have k := Int.lt_floor_add_one x
  by_cases hx : Int.fract x < t
  · rw [Set.indicator_of_mem (show t ∈ Ioo (Int.fract x) 1 from ⟨hx,ht.2⟩),
      floorShift,← Int.cast_one (R := ℝ),← Int.cast_sub,Int.cast_inj,Int.floor_eq_iff]
    rw [Int.fract] at hx
    push_cast
    constructor <;> linarith only [ht.2,h,hx]
  · rw [Set.indicator_of_notMem (show t ∉ Ioo (Int.fract x) 1 from fun he => hx he.1),
      sub_zero,floorShift,Int.cast_inj,Int.floor_eq_iff]
    rw [Int.fract] at hx
    constructor <;> linarith only [ht.1,k,hx]

theorem floorShift_mean (x : ℝ) :
    Integrable (floorShift x) offsetLaw ∧ (∫ t, floorShift x t ∂offsetLaw) = x-1 := by
  let S := Ioo (Int.fract x) 1
  have hs : MeasurableSet S := measurableSet_Ioo
  have hh : S ⊆ Ico (0:ℝ) 1 := fun _ he =>
    ⟨(Int.fract_nonneg _).trans he.1.le,he.2⟩
  have he : floorShift x =ᵐ[offsetLaw] fun t =>
      (⌊x⌋:ℝ) - S.indicator (fun _ => (1:ℝ)) t :=
    (ae_restrict_mem measurableSet_Ico).mono fun _ ht => floorShift_eq x ht
  have hi := (integrable_const (μ := offsetLaw) (1:ℝ)).indicator hs
  refine ⟨((integrable_const _).sub hi).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub (integrable_const _) hi,integral_const,
    integral_indicator_const _ hs,probReal_univ,one_smul,smul_eq_mul,mul_one]
  have hr : offsetLaw.real S = 1-Int.fract x := by
    rw [offsetLaw,Measure.real,Measure.restrict_apply hs,inter_eq_left.mpr hh,
      ← Measure.real]
    exact Real.volume_real_Ioo_of_le (Int.fract_lt_one x).le
  rw [hr,Int.fract]
  ring

end StrongAdditivity
