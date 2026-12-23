import StrongAdditivity.IntegralScore
import StrongAdditivity.TestOptimal

/-! # Balancing the continuous objective gap and the probe directions -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {o : Ordering u} {c a : ℝ}

/-- Near-maximization for the continuous objective in the two-copy argument. -/
structure Maximizing (w : u.Samples K C) (o : Ordering u) (c : ℝ) : Prop where
  bound : Majorant o K C c
  gap : w.scale.Fast fun j => c * tupleMass (w j).Y - objective o K C (w j).Y
  source : ∃ Y : w.Tuples, (∀ j, tupleMass (Y j) = 1) ∧
    w.scale.Fast (fun j => c - objective o K C (Y j)) ∧
    w.scale.Fast (fun j => √(tupleMass ((w j).Y - Y j))) ∧
    w.scale.Fast (fun j => Real.exp (-√((w.scale.x j)⁻¹)))

def SmallGap (o : Ordering u) (c : ℝ) (d : w.Cut) : Prop :=
  ∀ᶠ j in atTop, c * tupleMass (w j).Y - objective o K C (w j).Y ≤ d.rate j ^ 62

omit [DecidableEq I] in
theorem Maximizing.adaptive (hm : Maximizing w o c) (v : w.Probe) :
    ∃ d : w.Cut, Close v d ∧ SmallGap o c d := by
  obtain ⟨d,hd⟩ := w.adaptive_power (v.error.add hm.gap.abs) 7
  have he : ∀ᶠ j in atTop, √(tupleMass (v.D j - v.T j)) +
      |c * tupleMass (w j).Y - objective o K C (w j).Y| ≤ d.rate j ^ 128 :=
    hd.mono fun _ hj => (le_abs_self _).trans hj
  refine ⟨d,?_,?_⟩
  · exact he.mono fun j hj => (le_add_of_nonneg_right (abs_nonneg _)).trans hj
  filter_upwards [he] with j hj
  apply (le_abs_self _).trans
  exact ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hj).trans
    (pow_le_pow_of_le_one (d.pos j).le (d.small j) (by decide))

variable [DecidableEq E]

theorem scaled_mass (o : Ordering u) (d : w.Cut) (hk : OrthogonalMap K (fun _ => 1)) :
    w.scale.Moderate (fun j => d.rate j ^ 2 * mass (average o hk (d.rate j))) := by
  let b := 1 + u.ε * (2 * Fintype.card I * 64 +
      4 * ((o.rows.card : ℝ) + o.cols.card))
  apply (DecayScale.Moderate.const w.scale b).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [average_mass o hk (d.pos j) (d.small j)]
  have hp := pow_pos (d.pos j) 2
  have he := pow_le_one₀ (d.pos j).le (d.small j) (n := 2)
  have hl := sub_nonneg.mpr ((one_le_inv₀ hp).mpr he)
  have ht := u.pos
  rw [abs_of_nonneg (by positivity)]
  have h₀ := mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ u.ε * (4 * ((o.rows.card : ℝ) + o.cols.card)))
  have h₁ := mul_nonneg (by positivity : 0 ≤ u.ε * (2 * (Fintype.card I : ℝ) * 64)) hp.le
  unfold b
  have hx := congrArg (fun z => u.ε * (2 * (Fintype.card I : ℝ) * 64) * z)
    (mul_inv_cancel₀ hp.ne')
  linarith only [he,h₀,h₁,hx]

theorem truncations (h : CycleData u K C a) (hm : Maximizing w o c) (d : w.Cut)
    (hg : SmallGap o c d) :
    Truncations d (fun j => average o h.regular.orthogonal (d.rate j))
      (fun j => adjustedCost o C c (d.rate j)) := by
  refine ⟨fun j => average_exact o _ (d.pos j) (d.small j),
    fun j => dominated o _ hm.bound (d.pos j) (d.small j),
    fun j => adjusted_hermitian o c h.herm _,fun j => adjusted_linked o c h.linked _,?_,
    scaled_mass o d _,1 + u.ε * Fintype.card I * 16 * (64/31),?_,?_⟩
  · apply (DecayScale.Moderate.const w.scale (chargeBound o C c)).of_bound
    exact Eventually.of_forall fun j =>
      (abs_of_nonneg (costSize_nonneg _)).trans_le (cost_bound o c C (d.pos j))
  · have := u.pos
    positivity
  exact hg.mono fun j hj => near o _ (d.pos j) (d.small j) (w j).Y (w j).upper hj

end StrongAdditivity.IntegralProbe
