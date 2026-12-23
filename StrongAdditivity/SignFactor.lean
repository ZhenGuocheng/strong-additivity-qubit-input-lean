import StrongAdditivity.ShearGram
import StrongAdditivity.PenaltyFamily

/-! # The triangular factor of the two-sign average -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {l a : ℝ}

def signFactor (l : ℝ) : CMatrix Bool :=
  of fun i j => ((if i then (if j then 2*√(l*(1-l)) else 0)
    else if j then 1-2*l else 1 : ℝ) : ℂ)

def signGram (l : ℝ) : CMatrix Bool :=
  of fun i j => if i = j then 1 else ((1-2*l : ℝ) : ℂ)

theorem sign_factor (hl : l ∈ Icc (0:ℝ) 1) :
    (signFactor l)ᴴ * signFactor l = signGram l := by
  have he := congrArg Complex.ofReal (Real.sq_sqrt (mul_nonneg hl.1 (sub_nonneg.mpr hl.2)))
  push_cast at he
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply,signFactor,signGram]
  linear_combination 4 * he

theorem sign_gram_pos (hl : l ∈ Icc (0:ℝ) 1) : 0 ≤ signGram l := by
  rw [← sign_factor hl]
  exact (posSemidef_conjTranspose_mul_self _).nonneg

theorem sign_gram_bounds (hl : l ≤ 1/2) :
    (2*l) • (1 : CMatrix Bool) ≤ signGram l ∧ signGram l ≤ (2*(1-l)) • (1 : CMatrix Bool) := by
  have hh : 0 ≤ 1-2*l := by linarith
  constructor
  · rw [← sub_nonneg,show signGram l - (2*l) • (1 : CMatrix Bool) = (1-2*l) • signGram 0 by
      ext i j; cases i <;> cases j <;> simp [signGram,Complex.real_smul]]
    exact smul_nonneg hh (sign_gram_pos ⟨le_rfl,zero_le_one⟩)
  · rw [← sub_nonneg,show (2*(1-l)) • (1 : CMatrix Bool) - signGram l = (1-2*l) • signGram 1 by
      ext i j; cases i <;> cases j <;> simp [signGram,Complex.real_smul] <;> ring]
    exact smul_nonneg hh (sign_gram_pos ⟨zero_le_one,le_rfl⟩)

def signSlot (l x : ℝ) (b : Bool) := signFactor l * spot b x

theorem sign_slot_gram (hl : l ∈ Icc (0:ℝ) 1) (x : ℝ) (b : Bool) :
    spot b x * (signFactor l)ᴴ * (spot b x * (signFactor l)ᴴ)ᴴ = spot b x * (spot b x)ᴴ := by
  rw [Matrix.conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc
    (signFactor l)ᴴ,sign_factor hl]
  ext i j
  cases b <;> cases i <;> cases j <;> simp [Matrix.mul_apply,spot,signGram]

theorem sign_inner (hl : l ∈ Icc (0:ℝ) 1) (x : ℝ) (b : Bool) :
    hsInner (signSlot l x b) (signSlot l x b) = (((x/2)^2 : ℝ) : ℂ) := by
  have h := sign_slot_gram hl x b
  rw [conjTranspose_mul,conjTranspose_conjTranspose,spot_herm] at h
  rw [hsInner,signSlot,conjTranspose_mul,spot_herm,h]
  cases b <;> simp [Matrix.trace,Matrix.mul_apply,spot,sq]

theorem sign_zero (l x y : ℝ) : signSlot l x false * (signSlot l y true)ᴴ = 0 := by
  rw [signSlot,signSlot,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (spot _ _),
    spot_zero,Matrix.zero_mul,Matrix.mul_zero]

theorem sign_cross (l x y : ℝ) : hsInner (signSlot l x false) (signSlot l y true) = 0 := by
  simp [hsInner_apply,signSlot,spot,Matrix.mul_apply]

theorem sign_off (l x : ℝ) (b e : Bool) : (signSlot l x b)ᴴ (!b) e = 0 := by
  cases b <;> simp [signSlot,spot,Matrix.mul_apply]

end StrongAdditivity.IntegralProbe
