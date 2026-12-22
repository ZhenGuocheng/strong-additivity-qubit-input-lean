import StrongAdditivity.Adaptive
import StrongAdditivity.FirstRate

/-! # Stationarity along every direction of polynomially bounded mass -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT Filter Topology

theorem DecayScale.Fast.pow {s : DecayScale} {f : ℕ → ℝ} (h : s.Fast f) {n : ℕ} (hn : 0 < n) :
    s.Fast (fun j => f j ^ n) := by
  cases n with
  | zero => exact False.elim ((lt_irrefl _) hn)
  | succ n => simpa only [pow_succ] using (h.moderate.pow n).mul_fast h

namespace Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I}
    (w : u.Samples K C) (hk : OrthogonalMap K (fun _ => 1))

omit [DecidableEq I] [Nonempty I] [DecidableEq E] in
theorem moderate_mass : w.scale.Moderate (fun j => tupleMass (w j).Y) := by
  apply (DecayScale.Moderate.const w.scale 2).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (tupleMass_nonneg _)]
  exact (w j).upper

omit [DecidableEq I] [Nonempty I] [DecidableEq E] in
theorem moderate_error {Z : (j : ℕ) → I → CMatrix (w j).A}
    (hm : w.scale.Moderate (fun j => tupleMass (Z j))) :
    w.scale.Moderate (fun j => gainError B (w j).Y (Z j)) := by
  have h := ((w.moderate_mass.add hm).add (DecayScale.Moderate.const w.scale 1)).sqrt
  exact ((DecayScale.Moderate.const w.scale (2 * variationFactor I B)).mul h).mul hm.sqrt

theorem stationary (ho : w.Optimal) (hc : C.IsHermitian) (h : u.Separated) (d : w.Cut)
    {Z : (j : ℕ) → I → CMatrix (w j).A} (hm : w.scale.Moderate (fun j => tupleMass (Z j))) :
    w.scale.Fast (fun j => u.first hk C (d.k j) (w j).Y (Z j)) := by
  have ha := DecayScale.Moderate.const w.scale (1 + 4 * u.ε * u.penaltyFactor)
  have hb := (DecayScale.Moderate.const w.scale u.weightBound).mul (w.moderate_error hm)
  have hd := (DecayScale.Moderate.const w.scale (costSize C + |u.optimum K C|)).mul hm
  apply (((ha.add hb).add hd).mul_fast (d.fast.pow (by decide : 0 < 15))).of_bound
  exact Eventually.of_forall fun j => w.first_rate hk ho hc h (d.le j) (Z j)

end Regulation.Samples
end StrongAdditivity
