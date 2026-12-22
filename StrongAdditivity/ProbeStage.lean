import StrongAdditivity.IntegralScore
import StrongAdditivity.InvertibleFloor
import StrongAdditivity.ContinuousScale
import StrongAdditivity.ProbeSquare
import StrongAdditivity.ModularTransport

/-! # Finite-dimensional data at an arbitrary real comparison scale -/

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

/-- One dimension, a unit tuple, its repair, and the two prescribed actions. -/
structure Stage (I : Type) where
  A : Type
  [fin : Fintype A]
  [dec : DecidableEq A]
  initial : I → CMatrix A
  Y : I → CMatrix A
  N : I → CMatrix A
  W : I → CMatrix A

attribute [instance] Stage.fin Stage.dec

namespace Stage
variable (s : Stage I)

/-- The initial and repaired estimates at r = 1/M, with a common error δ.
The polynomial bound on each of the three operator norms is M^d. -/
structure Bounds (o : Ordering u) (K : I → Matrix B E ℂ) (C : CMatrix I)
    (c : ℝ) (d : ℕ) (r δ : ℝ) : Prop where
  unit : tupleMass s.initial = 1
  gap : |c - objective o K C s.initial| ≤ δ
  change : √(tupleMass (s.Y - s.initial)) ≤ δ
  mass : |tupleMass s.Y - 1| ≤ δ
  invertible : ∀ i, IsUnit (s.Y i)
  compare : ComparableGrams u.row.mate u.col.mate (r^2) s.Y
  row : ∀ i, s.N (u.row.mate i) = s.N i
  col : ∀ i, s.W (u.col.mate i) = s.W i
  left : ∀ i, ‖s.N i‖ ≤ (r^d)⁻¹
  right : ∀ i, ‖s.W i‖ ≤ (r^d)⁻¹
  relative : ∀ i, ‖(leftRoot (s.Y i))⁻¹ * s.N i * leftRoot (s.Y i)‖ ≤ (r^d)⁻¹
  agree : ∀ i, HS (s.N i * s.Y i - s.Y i * s.W i) ≤ δ

def link (m : LinkKind) (k i : I) : CMatrix s.A :=
  match m with
  | .row => 1
  | .col => ((polar_form (s.Y k)).choose : CMatrix s.A) *
      ((polar_form (s.Y i)).choose : CMatrix s.A)ᴴ

def flow (u : Regulation I) (m : LinkKind) (i : I) (t : ℝ) :=
  let k := neighbor u m i
  Frequency.power (rowG s.Y k) t * s.link m k i * Frequency.power (rowG s.Y i) (-t)

/-- The two estimates, simultaneously for every link and all frequencies in the interval. -/
structure Conclusions (o : Ordering u) (b e : ℝ) : Prop where
  row : ∀ i ∈ o.rows, |iterated (rowSquare s.Y s.N i (u.row.mate i))| ≤ e
  col : ∀ i ∈ o.cols, |iterated (colSquare s.Y s.N i (u.col.mate i))| ≤ e
  transport : ∀ m i t, |t| ≤ b →
    HS ((s.N (neighbor u m i) * s.flow u m i t - s.flow u m i t * s.N i) *
      CFC.sqrt (rowG s.Y i)) ≤ e

end Stage

end StrongAdditivity.IntegralProbe
