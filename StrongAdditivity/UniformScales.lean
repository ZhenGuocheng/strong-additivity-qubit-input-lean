import StrongAdditivity.StageBounds
import StrongAdditivity.IntegralSupremum

/-! # Uniform estimates on variable families at real comparison scales -/

noncomputable section
namespace StrongAdditivity.Paper
open QIT Matrix Filter
open scoped MatrixOrder ComplexOrder Topology

section RealScales

open StrongAdditivity.IntegralProbe StrongAdditivity.Regulation StrongAdditivity.Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E] {u : Regulation I}
    {K : I → Matrix B E ℂ} {C : CMatrix I} {a b : ℝ}

/-- S4 and S5 for arbitrary families, with a common threshold that precedes
    the choice of stage, dimension, action parameter, link and frequency. -/
theorem real_scales (o : Ordering u) (hd : CycleData u K C a) (ha : a ≤ 1/2)
    (hb : 0 < b) (d : ℕ) {α : ℝ → Type} (s : (M : ℝ) → α M → Stage I)
    (h : ∀ k : ℕ, ∀ᶠ M : ℝ in atTop, ∀ p : α M,
      (s M p).Bounds o K C (bestScore o K C) d M⁻¹ ((M^k)⁻¹)) :
    ∀ q : ℕ, ∀ᶠ M : ℝ in atTop, ∀ p : α M,
      let v := s M p
      (∀ i ∈ o.rows, |iterated (rowSquare v.Y v.N i (u.row.mate i))| ≤ (M^q)⁻¹) ∧
      (∀ i ∈ o.cols, |iterated (colSquare v.Y v.N i (u.col.mate i))| ≤ (M^q)⁻¹) ∧
      (∀ m i t, |t| ≤ b →
        HS ((v.N (neighbor u m i) * v.flow u m i t - v.flow u m i t * v.N i) *
          CFC.sqrt (rowG v.Y i)) ≤ (M^q)⁻¹) := by
  intro q
  obtain ⟨k, hk⟩ := uniform_estimates hd ha (best_majorant o hd.regular.orthogonal hd.herm)
    hb.le d q
  filter_upwards [hk, h k] with M he hm p
  have e := he _ (hm p)
  exact ⟨e.row, e.col, e.transport⟩

end RealScales

end StrongAdditivity.Paper
