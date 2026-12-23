import StrongAdditivity.ChosenLevel
import StrongAdditivity.SmoothChange

/-! # Uniform total mass and change at the common cutoff -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
variable [DecidableEq E] {p : ℝ} (o : Ordering u)

def massCeiling (o : Ordering u) :=
  1 + u.ε * (2 * Fintype.card I * 64 + 4 * ((o.rows.card : ℝ) + o.cols.card))

omit [DecidableEq I] in
theorem massCeiling_pos : 0 < massCeiling o := by
  unfold massCeiling
  have := u.pos
  positivity

theorem mass_ceiling (hk : OrthogonalMap K (fun _ => 1)) (hp : 0 < p) (hp' : p ≤ 1) :
    |p^2 * mass (smoothed o hk p)| ≤ massCeiling o := by
  rw [smoothed_mass o hk hp hp']
  have hpos := pow_pos hp 2
  have he := pow_le_one₀ hp.le hp' (n := 2)
  have hl := sub_nonneg.mpr ((one_le_inv₀ hpos).mpr he)
  have ht := u.pos
  rw [abs_of_nonneg (by positivity)]
  have h₀ := mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ u.ε * (4 * ((o.rows.card : ℝ) + o.cols.card)))
  have h₁ := mul_nonneg (by positivity : 0 ≤ u.ε * (2 * (Fintype.card I : ℝ) * 64)) hpos.le
  unfold massCeiling
  have hx := congrArg (fun z => u.ε * (2 * (Fintype.card I : ℝ) * 64) * z)
    (mul_inv_cancel₀ hpos.ne')
  linarith only [he,h₀,h₁,hx]


theorem variation_growth (d : Level w.scale) (hk : OrthogonalMap K (fun _ => 1)) :
    w.scale.Moderate (fun j => d.rate j ^ 2 * mass (smoothed o hk (d.rate j))) :=
  (DecayScale.Moderate.const w.scale (massCeiling o)).of_bound
    (Eventually.of_forall fun j => mass_ceiling o hk (d.pos j) (d.small j))

theorem close_change {A : Type} [Fintype A] [DecidableEq A] {Y W : I → CMatrix A}
    (hk : OrthogonalMap K (fun _ => 1)) (hp : 0 < p) (hp' : p ≤ 1)
    (hd : √(tupleMass (W-Y)) ≤ p^128)
    (hc : Change (smoothed o hk p) Y W (8 * variationFactor I B * √(tupleMass (W-Y)))) :
    |value (smoothed o hk p) W - value (smoothed o hk p) Y| ≤
      massCeiling o * (8*variationFactor I B) * p^112 := by
  have hv : 0 ≤ variationFactor I B := by
    unfold variationFactor
    exact add_nonneg (add_nonneg (holderFactor_nonneg _ _) (holderFactor_nonneg _ _))
      (holderFactor_nonneg _ _)
  unfold Change at hc
  apply hc.trans
  apply le_trans (mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ 8*variationFactor I B)) (by positivity)
      (abs_nonneg (mass (smoothed o hk p))))
  have he := mul_le_mul (mul_le_mul_of_nonneg_right (mass_ceiling o hk hp hp')
    (by positivity : 0 ≤ 8*variationFactor I B))
    (pow_le_pow_of_le_one hp.le hp' (by decide : 112 ≤ 126))
    (by positivity : 0 ≤ p^126) (mul_nonneg (massCeiling_pos o).le (by positivity))
  rw [abs_mul,abs_of_nonneg (sq_nonneg p)] at he
  exact le_trans (le_of_eq (by ring)) he

end StrongAdditivity.IntegralProbe
