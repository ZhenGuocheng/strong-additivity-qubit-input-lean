import StrongAdditivity.SVDFlag
import StrongAdditivity.PaddedGram

/-! # One lower bound for all the singular weights in the two-sided factorization -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open CoefficientFrame

theorem amplitude_floor (c r : ℝ) (i : Bool) :
    Real.exp (-|c|) / 2 ≤ amp (coordinates (c,r)) i ^ 2 := by
  have h₀ : Real.exp (-|c|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have h₁ : Real.exp (-|c|) ≤ Real.exp c := Real.exp_le_exp.mpr (neg_le.mpr (neg_le_abs _))
  have h₂ : Real.exp (-|c|) * Real.exp c ≤ 1 := by
    rw [← Real.exp_add,Real.exp_le_one_iff]
    linarith only [le_abs_self c]
  cases i
  · rw [amp,ite_eq_right (by decide),first_sq]
    change Real.exp (-|c|)/2 ≤ Real.exp c / (1+Real.exp c)
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [h₁,mul_le_of_le_one_left (Real.exp_pos c).le h₀]
  · rw [amp,ite_eq_left rfl,second_sq]
    change Real.exp (-|c|)/2 ≤ 1 - Real.exp c / (1+Real.exp c)
    rw [le_sub_comm,div_le_iff₀ (by positivity)]
    linarith only [h₂,h₀]

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {K : I → Matrix B E ℂ}

/-- The factor 1/2 in the two normalized probe maps is included in the estimate. -/
theorem coefficient_floors (s : ∀ i, SVDBasis (K i)) :
    ∃ b : ℝ, 0 < b ∧ ∀ l t : Segment, l.val ≤ t.val →
      (∀ i j, b*l.val ≤ (s i).d j ^ 2) ∧
      (∀ (c r : ℝ) (i : Bool), b*l.val*Real.exp (-|c|) ≤
        (amp (coordinates (c,r)) i / 2)^2) ∧
      (∀ i : Bool, b*l.val ≤ (if i then √t.val else 1)^2) := by
  obtain ⟨d,hd,hh⟩ := uniform_weights s
  let b := min d (1/8)
  have hb : b ≤ 1/8 := min_le_right _ _
  have hp : 0 < b := lt_min hd (by norm_num)
  refine ⟨b,hp,fun l t ht => ?_⟩
  have h := mul_le_of_le_one_right hp.le l.property.2
  refine ⟨fun i j => h.trans ((min_le_left _ _).trans (hh i j)),?_,?_⟩
  · intro c r i
    have hf := mul_le_mul_of_nonneg_right (h.trans hb) (Real.exp_pos (-|c|)).le
    linarith only [hf,amplitude_floor c r i]
  · intro i
    have hl : b*l.val ≤ t.val :=
      (mul_le_of_le_one_left l.property.1 (show b ≤ 1 by linarith)).trans ht
    cases i
    · simpa using hl.trans t.property.2
    · simpa only [↓reduceIte,Real.sq_sqrt t.property.1] using hl

end StrongAdditivity.IntegralProbe
