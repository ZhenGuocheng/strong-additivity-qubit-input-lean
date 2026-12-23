import StrongAdditivity.LevelBudget

/-! # The seven-eighths near-optimality bound after moving the maximizer -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    (o : Ordering u) {c a : ℝ}
variable [DecidableEq E] [Nonempty I] {p : ℝ}

def expense (o : Ordering u) (B : Type) [Fintype B] (C : CMatrix I) (c : ℝ) :=
  1 + u.ε * Fintype.card I * (68*(64/59)+2176)*2 +
    chargeBound o C c * 5 + massCeiling o * (8*variationFactor I B)

theorem gap_after_repair {A : Type} [Fintype A] [DecidableEq A]
    (h : CycleData u K C a) (ha : a ≤ 1/2) (hp : 0 < p) (hp' : p ≤ 1)
    {Y W : I → CMatrix A} (hy : tupleMass Y = 1) (hd : √(tupleMass (W-Y)) ≤ p^128)
    (hg : c - objective o K C Y ≤ p^128) :
    (blockCost (adjustedCost o C c p) W).re - value (smoothed o h.regular.orthogonal p) W ≤
      |expense o B C c| * p^112 := by
  have hw : tupleMass (W-Y) ≤ 1 := by
    have hh := hd.trans (pow_le_one₀ hp.le hp')
    simpa using (Real.sqrt_le_iff.mp hh).2
  have hh : tupleMass Y ≤ 2 := by rw [hy]; norm_num
  have hu := pow_le_pow_of_le_one hp.le hp' (by decide : 112 ≤ 128)
  have hm := smooth_near (c := c) (C := C) Y o h.regular.orthogonal hp hp' hh
    (by rw [hy,mul_one]; exact hg.trans hu)
  have hv := close_change o h.regular.orthogonal hp hp' hd
    (smoothed_change o h ha hp hp' (by rw [hy]; norm_num) hh hw)
  have hn := (costSize_nonneg _).trans (cost_bound o c C hp)
  have hc := (abs_le.mp (adjusted_change o c hp h.herm hh hw)).2.trans
    (mul_le_mul_of_nonneg_left (hd.trans hu) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hp.le 112))
  unfold expense
  linarith only [hm,hc,(abs_le.mp hv).1]

end StrongAdditivity.IntegralProbe
