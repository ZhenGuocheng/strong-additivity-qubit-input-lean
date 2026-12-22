import StrongAdditivity.ProbeStage

/-! # Passing from an arbitrary scale to a single comparable sample -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
open scoped Matrix.Norms.L2Operator
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {o : Ordering u}
    {c a r δ b : ℝ} {d q j : ℕ}

/-- The input threshold and requested precision both depend on the sample index.
The dimension is unrestricted. -/
structure Slice (o : Ordering u) (K : I → Matrix B E ℂ) (C : CMatrix I)
    (c : ℝ) (d j : ℕ) where
  s : Stage I
  r : ℝ
  pos : 0 < r
  le : r ≤ threshold u j
  data : s.Bounds o K C c d r (tolerance r j)

namespace Slice
variable (x : Slice o K C c d j)

def n := (bracket_exists u x.pos x.le).choose

theorem bracket : Bracket u x.r j x.n :=
  (bracket_exists u x.pos x.le).choose_spec

theorem distance_le : |tupleMass x.s.Y - 1| ≤ 1/2 := x.data.mass.trans x.bracket.half

theorem grams : ComparableGrams u.row.mate u.col.mate (u.p^x.n) x.s.Y := by
  constructor
  · exact fun i => (smul_le_smul_of_nonneg_right x.bracket.upper (rowG_pos x.s.Y (u.row.mate i))).trans
      (x.data.compare.1 i)
  · exact fun i => (smul_le_smul_of_nonneg_right x.bracket.upper
      (posSemidef_conjTranspose_mul_self (x.s.Y (u.col.mate i))).nonneg).trans (x.data.compare.2 i)

variable [Nonempty I]

theorem floor : ∃ δ : ℝ, 0 < δ ∧ GramFloor δ x.s.Y := by
  have hm := abs_le.mp x.distance_le
  let _ : Nonempty x.s.A := nonempty_of_mass (Y := x.s.Y) (by linarith)
  exact floor_exists x.data.invertible

def sample : u.Sample K C j where
  n := x.n
  large := x.bracket.large
  A := x.s.A
  Y := x.s.Y
  N := 0
  δ := x.floor.choose
  pos := x.floor.choose_spec.1
  floor := x.floor.choose_spec.2
  compare := x.grams
  lower := by linarith [(abs_le.mp x.distance_le).1]
  upper := by linarith [(abs_le.mp x.distance_le).2]
  mass := x.data.mass.trans x.bracket.error

end Slice

end StrongAdditivity.IntegralProbe
