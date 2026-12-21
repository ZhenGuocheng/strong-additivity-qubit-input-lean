import StrongAdditivity.Pinching
import StrongAdditivity.FiniteGrowth
import StrongAdditivity.ControlledAction

/-! # Pinching in varying dimensions and estimates in two norms -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y : SeqMat A}
open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace DecayScale

def HSBound (s : DecayScale) (X : SeqMat A) := s.Moderate fun j => HS (X j)

theorem HSBound.left (hx : s.HSBound X) (hy : s.Poly Y) : s.HSBound (Y * X) := by
  apply (Moderate.mul hy hx).of_bound
  exact Eventually.of_forall fun j => (abs_of_nonneg (HS_nonneg _)).trans_le (HS_mul_left _ _)

theorem small_action (hy : s.HSBound Y) {Z : SeqMat A}
    (he : s.Fast fun j => ‖X j - Z j‖) : s.Near (X*Y) (Z*Y) := by
  rw [Near,← sub_mul]
  apply (he.mul_mod hy).of_bound
  exact Eventually.of_forall fun j => (abs_of_nonneg (HS_nonneg _)).trans_le (HS_mul_left _ _)

theorem Poly.of_close (hx : s.Poly X) (he : s.Fast fun j => ‖X j - Y j‖) : s.Poly Y := by
  have hp : s.Poly (X-Y) := he.moderate
  simpa only [sub_sub_cancel] using hx.sub hp

end DecayScale

abbrev SeqPinch (A : ℕ → Type) [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] :=
  (j : ℕ) → Pinching (A j)

namespace SeqPinch
variable (P : SeqPinch A)

def rounded : SeqMat A := fun j => (P j).round
def pin (X : SeqMat A) : SeqMat A := fun j => (P j).cut (X j)

theorem rounded_adj : seqAdj P.rounded = P.rounded := funext fun j => (P j).round_adj

theorem pin_adj (X : SeqMat A) : P.pin (seqAdj X) = seqAdj (P.pin X) :=
  funext fun j => (P j).cut_adj _

theorem self (hx : seqAdj X = X) : seqAdj (P.pin X) = P.pin X := by rw [← P.pin_adj,hx]

theorem poly (hx : s.Poly X) : s.Poly (P.pin X) := by
  apply DecayScale.Moderate.of_bound hx
  exact Eventually.of_forall fun j => (abs_of_nonneg (norm_nonneg _)).trans_le ((P j).cut_norm _)

theorem bound (hx : s.HSBound X) : s.HSBound (P.pin X) := by
  apply DecayScale.Moderate.of_bound hx
  exact Eventually.of_forall fun j => (abs_of_nonneg (HS_nonneg _)).trans_le ((P j).cut_hs _)

theorem near (he : s.Near X Y) : s.Near (P.pin X) (P.pin Y) := by
  apply DecayScale.Fast.of_bound he
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (HS_nonneg _)]
  change HS ((P j).cut (X j) - (P j).cut (Y j)) ≤ _
  rw [← Pinching.cut_sub]
  exact (P j).cut_hs _

theorem pin_mul (X Y : SeqMat A) : P.pin (X * P.pin Y) = P.pin X * P.pin Y :=
  funext fun j => (P j).cut_mul _ _

theorem comm (X : SeqMat A) : P.rounded * P.pin X = P.pin X * P.rounded :=
  funext fun j => (P j).round_comm _

theorem preserve (hx : P.pin X = X) (he : X * Y = Y * X) :
    X * P.pin Y = P.pin Y * X :=
  funext fun j => (P j).preserve (X := X j) (Y := Y j) (congrFun hx j) (congrFun he j)

end SeqPinch
end StrongAdditivity
