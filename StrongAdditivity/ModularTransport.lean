import StrongAdditivity.LinkFrequency

/-! # The unitary on each oriented link at an arbitrary frequency -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Frequency
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}

/-- A row and a column remain distinct even when their endpoints coincide. -/
inductive LinkKind where
  | row
  | col
  deriving DecidableEq

instance : Fintype LinkKind where
  elems := {.row,.col}
  complete x := by cases x <;> simp

def neighbor (u : Regulation I) (m : LinkKind) (i : I) : I :=
  match m with
  | .row => u.row.mate i
  | .col => u.col.mate i

omit [Fintype I] in
theorem reverse_neighbor (u : Regulation I) (m : LinkKind) (i : I) :
    neighbor u m (neighbor u m i) = i := by
  cases m
  · exact u.row.flip _
  · exact u.col.flip _

def connector (w : u.Samples K C) (m : LinkKind) (k i : I) : SeqMat w.Sizes :=
  match m with
  | .row => 1
  | .col => polarSeq (w.block k) * seqAdj (polarSeq (w.block i))

/-- The source vertex is i and the target is k. -/
def propagator (w : u.Samples K C) (m : LinkKind) (k i : I) (τ : ℕ → ℝ) :=
  powers (w.block k) τ * w.connector m k i * powers (w.block i) (-τ)

theorem propagator_eq (w : u.Samples K C) (m : LinkKind) (k i : I) (τ : ℕ → ℝ) (j : ℕ) :
    w.propagator m k i τ j =
      power (rowG (w j).Y k) (τ j) * w.connector m k i j * power (rowG (w j).Y i) (-τ j) := rfl

theorem propagator_unit (w : u.Samples K C) (m : LinkKind) (k i : I) (τ : ℕ → ℝ) :
    UnitarySeq (w.propagator m k i τ) := by
  have h : UnitarySeq (w.connector m k i) := by
    cases m
    · exact .one _
    · exact (polar_unit _).mul (polar_unit _).adj
  exact ((powers_unit _ _).mul h).mul (powers_unit _ _)

theorem propagator_reverse (w : u.Samples K C) (m : LinkKind) (k i : I) (τ : ℕ → ℝ) :
    w.propagator m i k τ = seqAdj (w.propagator m k i τ) := by
  have he : seqAdj (w.connector m k i) = w.connector m i k := by
    cases m
    · exact funext fun _ => Matrix.conjTranspose_one
    · simp only [connector,seqAdj_mul,seqAdj_adj]
  rw [propagator,propagator,seqAdj_mul,seqAdj_mul,he,powers_adj,powers_adj,neg_neg,mul_assoc]

def transportError (w : u.Samples K C) (N : w.Operators) (m : LinkKind) (i : I) (τ : ℕ → ℝ) :=
  let k := neighbor u m i
  let P := w.propagator m k i τ
  fun j => HS ((N k j * P j - P j * N i j) * leftRoot (w.block i j))

variable [Nonempty I] [DecidableEq I] [DecidableEq E]
    {N W : w.Operators} {b : ℝ} {τ : ℕ → ℝ}

theorem Compatible.frequencies {P : w.Family} (hp : w.Compatible P) (h : w.Hypotheses)
    (m : LinkKind) (i : I) (ht : ∀ j, |τ j| ≤ b) :
    w.scale.Near (w.propagator m (neighbor u m i) i τ * (P i).L * rootSeq (w.block i))
      ((P (neighbor u m i)).L * w.propagator m (neighbor u m i) i τ * rootSeq (w.block i)) := by
  cases m with
  | row =>
    have hr := Compatible.row_frequency (i := i) (k := u.row.mate i) h hp rfl ht
    dsimp only [neighbor,propagator,connector]
    rw [mul_one]
    exact hr
  | col =>
    have hc := Compatible.col_frequency (i := i) (k := u.col.mate i) h hp rfl ht
    dsimp only [neighbor,propagator,connector]
    exact hc

theorem LinkActions.transport (ha : w.LinkActions N W) (h : w.Hypotheses) (m : LinkKind)
    (i : I) (ht : ∀ j, |τ j| ≤ b) : w.scale.Fast (w.transportError N m i τ) := by
  have hh := (ha.compatible.frequencies h m i ht).symm
  rw [DecayScale.Near,← sub_mul] at hh
  exact hh

end StrongAdditivity.Regulation.Samples
