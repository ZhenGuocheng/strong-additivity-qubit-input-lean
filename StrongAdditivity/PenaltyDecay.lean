import StrongAdditivity.IntegralTests
import StrongAdditivity.WeightedComm

/-! # A uniform interval estimate for one logarithmic commutator -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {o : Ordering u} {c a : ℝ}
    [DecidableEq E] {v : w.Probe} {h : CycleData u K C a} (s : Tests v o h)

include s in
theorem Tests.extract_fast (S : Segment → GainMap I) (b : Bool) (hs : Joint S)
    (had : ∀ t, Admissible u B E a (S t) b)
    (hpart : ∀ p f, Shares o h.regular.orthogonal p f →
      ordered p S f ≤ u.ε⁻¹ * average o h.regular.orthogonal p f)
    (q : ℕ → ℝ)
    (hq : ∀ j, ∀ t : Segment, 1/2 ≤ t.val →
      q j ^ 2 ≤ (2*√((w.scale.x j)⁻¹)+1)^2 *
        hsSq ((S t).residual (w j).Y (if b then v.D j else v.T j))) :
    w.scale.Fast q := by
  have ht := DecayScale.Moderate.const w.scale 2
  have hc := ((ht.mul (DecayScale.Moderate.inv_scale w.scale).sqrt).add
    (DecayScale.Moderate.const w.scale 1)).pow 2
  apply DecayScale.Fast.of_sq
  apply (ht.mul_fast (hc.mul_fast s.fast)).of_bound
  filter_upwards [s.control,s.terms,s.low] with j hj hj' hl
  have hb := sq_nonneg (2*√((w.scale.x j)⁻¹)+1)
  have ho := ordered_lower hs (s.d.pos j) (s.d.small j) hl (s.radius j)
    (fun t => hj.nonneg (had t)) hb
    (fun t h' => (hq j t h').trans (mul_le_mul_of_nonneg_left (hj _ _ (had t)).2 hb))
  have he := ho.trans (mul_le_mul_of_nonneg_left (hpart _ _ hj') hb)
  rw [abs_of_nonneg (sq_nonneg _)]
  exact (div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mp he

end StrongAdditivity.IntegralProbe
