import StrongAdditivity.IntegralCost
import StrongAdditivity.TrialUpper

/-! # Truncation of the original regularized variational problem -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {I A B E : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {u : Regulation I} (o : Ordering u) {K : I → Matrix B E ℂ} {C : CMatrix I} {c p : ℝ}
    (hk : OrthogonalMap K (fun _ => 1))

/-- The regularized objective with both ordered Gram terms and one probe per link. -/
def objective (o : Ordering u) (K : I → Matrix B E ℂ) (C : CMatrix I) (Y : I → CMatrix A) :=
  J₀ K C Y + u.ε * (penalty u Y (Ioc 0 1) + pairObjective o Y)

def average (p : ℝ) : Average I := fun f =>
  f (GainMap.full K hk) + u.ε * (penaltyAverage u p f + 4 * probeSum o f)

theorem average_exact (hp : 0 < p) (hp' : p ≤ 1) : Exact (average o hk p) :=
  Exact.add (Exact.point _) (Exact.smul (Exact.add (penalty_exact u hp hp')
    (Exact.smul (exact_sum o) 4)) u.ε)

theorem average_mass (hp : 0 < p) (hp' : p ≤ 1) :
    mass (average o hk p) = 1 + u.ε * (2 * Fintype.card I * (64 * ((p^2)⁻¹-1)) +
      4 * ((o.rows.card : ℝ) + o.cols.card)) := by
  change 1 + u.ε * (mass (penaltyAverage u p) + 4 * mass (probeSum o)) = _
  rw [penalty_mass u hp hp',sum_mass]

theorem split (hp : 0 < p) (Y : I → CMatrix A) :
    (blockCost (adjustedCost o C c p) Y).re - value (average o hk p) Y =
      c * tupleMass Y - objective o K C Y +
        u.ε * (penalty u Y (Ioc 0 1) - penalty u Y (Ioc (cutoff p) 1)) := by
  have he : value (average o hk p) Y = (GainMap.full K hk).value Y +
      u.ε * (value (penaltyAverage u p) Y + 4 * value (probeSum o) Y) := rfl
  rw [he,GainMap.value_full,sum_penalty _ _ hp,adjusted_value,objective,fee_identity,J₀]
  ring

def Majorant (o : Ordering u) (K : I → Matrix B E ℂ) (C : CMatrix I) (c : ℝ) : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] (Y : I → CMatrix D),
    objective o K C Y ≤ c * tupleMass Y

theorem dominated (hma : Majorant o K C c) (hp : 0 < p) (hp' : p ≤ 1) :
    Dominated (average o hk p) (adjustedCost o C c p) := by
  intro D _ _ Y
  rw [← sub_nonneg,split o hk hp]
  exact add_nonneg (sub_nonneg.mpr (hma Y))
    (mul_nonneg u.pos.le (penalty_tail u Y hp hp').1)

theorem near (hp : 0 < p) (hp' : p ≤ 1) (Y : I → CMatrix A) (hy : tupleMass Y ≤ 2)
    (hg : c * tupleMass Y - objective o K C Y ≤ p^62) :
    (blockCost (adjustedCost o C c p) Y).re - value (average o hk p) Y ≤
      (1 + u.ε * Fintype.card I * 16 * (64/31)) * p^62 := by
  rw [split o hk hp]
  apply (add_le_add hg (mul_le_mul_of_nonneg_left (penalty_tail u Y hp hp').2 u.pos.le)).trans
  have he := mul_le_mul_of_nonneg_left hy
    (by have := u.pos; positivity : 0 ≤ u.ε * (Fintype.card I : ℝ) * 8 * (64/31) * p^62)
  linarith only [he]

end StrongAdditivity.IntegralProbe
