import StrongAdditivity.StageLimit

/-! # Dimension-free versions of Lemmas S4 and S5 at every sufficiently large real scale -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
open scoped Matrix.Norms.L2Operator
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {o : Ordering u}
    {c a r δ b : ℝ} {d q j : ℕ}
    [DecidableEq E] [Nonempty I] (h : CycleData u K C a) (ha : a ≤ 1/2)
    (hb : Majorant o K C c)

include h ha hb

/-- A common input accuracy works over all dimensions and choices of compatible
operators. Only the polynomial degree and the desired output power are fixed. -/
theorem finite_estimates (ht : 0 ≤ b) (d q : ℕ) :
    ∃ j : ℕ, ∀ r : ℝ, ∀ s : Stage I, 0 < r → r ≤ threshold u j →
      s.Bounds o K C c d r (tolerance r j) → s.Conclusions o b (r^q) := by
  by_contra! hn
  choose r s hr hle hd hbad using hn
  let x : Selection o K C c d := fun j => ⟨s j,r j,hr j,hle j,hd j⟩
  obtain ⟨j,hj⟩ := (x.estimates h ha hb ht q).exists
  exact hbad j hj

/-- A single threshold in the parameter M for the integral and the transport
estimate, including both orientations and every frequency in the interval. -/
theorem uniform_estimates (ht : 0 ≤ b) (d q : ℕ) :
    ∃ k : ℕ, ∀ᶠ M : ℝ in atTop, ∀ s : Stage I,
      s.Bounds o K C c d M⁻¹ ((M^k)⁻¹) → s.Conclusions o b ((M^q)⁻¹) := by
  obtain ⟨j,hj⟩ := finite_estimates h ha hb ht d q
  refine ⟨3*(j+1),?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),
    tendsto_inv_atTop_zero.eventually (gt_mem_nhds (threshold_pos u j))] with M hm hm'
  intro s hs
  rw [← inv_pow]
  exact hj M⁻¹ s (inv_pos.mpr hm) (le_of_lt hm') (by rw [tolerance,inv_pow]; exact hs)

end StrongAdditivity.IntegralProbe
