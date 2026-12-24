import StrongAdditivity.SmoothedFunctional
import StrongAdditivity.RangeLog
import StrongAdditivity.LogFactor

/-! # Dimension-independent logarithm bounds on all active components -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open RelativeLog
open scoped Matrix.Norms.L2Operator
variable {I B E A : Type} [Fintype I] [DecidableEq I] [Fintype B] [Fintype E]
    [Fintype A] [DecidableEq A] {u : Regulation I} {a p : ℝ} {S : GainMap I}

structure LogBounds (P : GainMap I → Prop) (Y : I → CMatrix A) (l r : ℝ) : Prop where
  left : ∀ S, P S → ∀ D, HS (S.leftLog Y D) ≤ l * √(tupleMass D)
  right : ∀ S, P S → ∀ D, HS (S.rightLog Y D) ≤ r * √(tupleMass D)

def ceilingFactor (I B : Type) [Fintype I] [Fintype B] (a p x : ℝ) :=
  logFactor I ((Fintype.card B : ℝ)+2) (a*cutoff p) x

omit [DecidableEq I] in
theorem ceiling_factor {J : Type} [Fintype J] {x : ℝ}
    (hd : Fintype.card J ≤ Fintype.card B + 2) :
    logFactor I (Fintype.card J) (a*cutoff p) x ≤ ceilingFactor I B a p x := by
  unfold ceilingFactor logFactor sizeCost
  have hh : (Fintype.card J : ℝ) ≤ Fintype.card B + 2 := by exact_mod_cast hd
  gcongr

theorem active_logs [Nonempty I] {Y : I → CMatrix A} {δ x : ℝ}
    (B E : Type) [Fintype B] [Fintype E]
    (ha : 0 < a) (ha' : a ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hx : 0 < x) (hx' : x ≤ 1) (hδ : 0 < δ) (hf : GramFloor δ Y)
    (hm : ComparableGrams u.row.mate u.col.mate x Y) :
    LogBounds (Active u B E a p) Y (ceilingFactor I B a p x) (ceilingFactor I E (a/4) p x) := by
  have h₀ := ((Matrix.PosDef.one : (1 : CMatrix A).PosDef).smul hδ).isStrictlyPositive
  constructor
  · rintro S ⟨b,hs⟩ D
    apply (uniform_row (Y := Y) S hs.weak (mul_pos ha (cutoff_pos hp))
      ((mul_le_of_le_one_right ha.le (cutoff_small hp hp')).trans ha')
      (fun i => Matrix.isStrictlyPositive_iff_posDef.mp (h₀.of_le (hf i).1))
      hx hx' hm.1 hs.row D).trans
    exact mul_le_mul_of_nonneg_right (ceiling_factor hs.dimB) (Real.sqrt_nonneg _)
  rintro S ⟨b,hs⟩ D
  apply (uniform_col (Y := Y) S hs.dual (mul_pos (by positivity) (cutoff_pos hp))
    ((mul_le_of_le_one_right (by positivity) (cutoff_small hp hp')).trans (by linarith))
    (fun i => Matrix.isStrictlyPositive_iff_posDef.mp (h₀.of_le (hf i).2))
    hx hx' hm.2 hs.col D).trans
  exact mul_le_mul_of_nonneg_right (ceiling_factor hs.dimE) (Real.sqrt_nonneg _)

theorem ceiling_moderate (I B : Type) [Fintype I] [Nonempty I] [Fintype B]
    {s : DecayScale} (d : Level s) (ha : 0 < a) :
    s.Moderate (fun j => ceilingFactor I B a (d.rate j) (s.x j)) :=
  moderate_factor I d ha (DecayScale.Moderate.const s _)

end StrongAdditivity.IntegralProbe
