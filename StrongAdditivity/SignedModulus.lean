import StrongAdditivity.SmoothModulus

/-! # Uniform control of the objective by the same cutoff on every matrix size -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {u : Regulation I} (o : Ordering u)
    {K : I → Matrix B E ℂ} {C : CMatrix I} {a p : ℝ} (h : CycleData u K C a)
    {A : Type} [Fintype A] [DecidableEq A]
    {Y W : I → CMatrix A}

def modulusFactor (o : Ordering u) (B : Type) [Fintype B] (C : CMatrix I) :=
  slopeBound o B C 0 + u.ε * Fintype.card I * (68*(64/59)+2176) * 2

theorem objective_sandwich (hp : 0 < p) (hp' : p ≤ 1) (Y : I → CMatrix A)
    (hy : tupleMass Y ≤ 2) :
    0 ≤ objective o K C Y - smoothObjective o h 0 p Y ∧
    objective o K C Y - smoothObjective o h 0 p Y ≤
      u.ε * Fintype.card I * (68*(64/59)+2176) * 2 * p^118 := by
  obtain ⟨h₁,h₂⟩ := smooth_change (C := C) (c := 0) Y o h.regular.orthogonal hp hp'
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy
    (by have := u.pos; positivity : 0 ≤ u.ε * Fintype.card I * (68*(64/59)+2176)))
    (pow_pos hp 118).le
  unfold smoothObjective
  constructor <;> linarith only [h₁,h₂,h₃]

include h in
theorem objective_modulus [Nonempty I] (ha : a ≤ 1/2) (hp : 0 < p) (hp' : p ≤ 1)
    (hy : tupleMass Y ≤ 2) (hw : tupleMass W ≤ 2) (hd : √(tupleMass (W-Y)) ≤ cutoff p) :
    |objective o K C W - objective o K C Y| ≤ modulusFactor o B C * p^118 := by
  have hu : tupleMass (W-Y) ≤ 1 := by
    have he := hd.trans (cutoff_small hp hp')
    nlinarith [Real.sq_sqrt (tupleMass_nonneg (W-Y)),Real.sqrt_nonneg (tupleMass (W-Y))]
  have ht : |smoothObjective o h 0 p W - smoothObjective o h 0 p Y| ≤
      slopeBound o B C 0 * p^118 := by
    have hv := slopeBound_nonneg (B := B) (C := C) o 0
    apply le_of_mul_le_mul_left _ (pow_pos hp 2)
    refine (smooth_lip o h ha 0 hp hp' hy hw hu).trans ?_
    rw [mul_left_comm (p^2),← pow_add]
    exact mul_le_mul_of_nonneg_left
      (hd.trans (pow_le_pow_of_le_one hp.le hp' (by decide : 2 + 118 ≤ 128))) hv
  obtain ⟨h₁,h₂⟩ := objective_sandwich o h hp hp' Y hy
  obtain ⟨h₃,h₄⟩ := objective_sandwich o h hp hp' W hw
  unfold modulusFactor
  rw [abs_le] at ht ⊢
  constructor <;> linarith only [h₁,h₂,h₃,h₄,ht]

end StrongAdditivity.IntegralProbe
