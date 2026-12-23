import StrongAdditivity.LinkPaths
import StrongAdditivity.Orbits

/-! # Zero frequency paths in the cut link graph -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Frequency IntegralProbe Filter
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i k l : I} {τ σ : ℕ → ℝ} {P Q : SeqMat w.Sizes} {m : LinkKind} {a b c : ℝ}
variable {v d e f g : I} {n : ℕ}

theorem zero_step (w : u.Samples K C) (m : LinkKind) (h : neighbor u m i = k) :
    w.FrequencyPath i k 1 (w.connector m k i) := by
  subst k
  have hh := FrequencyPath.step (w := w) m i _ BoundedFreq.zero
  rwa [propagator,neg_zero,powers_zero,powers_zero,one_mul,mul_one] at hh

theorem FrequencyPath.row_extension (h : w.FrequencyPath v i n P) (r : u.row.mate i = k) :
    w.FrequencyPath v k (1+n) P := by
  have he := (zero_step w .row (i := i) (k := k) r).comp h
  rwa [connector,one_mul] at he

theorem FrequencyPath.col_extension (h : w.FrequencyPath v i n P) (r : u.col.mate i = k) :
    w.FrequencyPath v k (1+n) (w.connector .col k i * P) :=
  (zero_step w .col (i := i) (k := k) r).comp h

def rightFrom (w : u.Samples K C) (i : I) (P : SeqMat w.Sizes) :=
  seqAdj (polarSeq (w.block i)) * P

theorem rightFrom_step (w : u.Samples K C) (i k : I) (P : SeqMat w.Sizes) :
    w.rightFrom k (w.connector .col k i * P) = w.rightFrom i P := by
  rw [rightFrom,connector,← mul_assoc,← mul_assoc,(polar_unit _).left,one_mul]
  rfl

/-- The omitted bipartite edge is v. The omitted link joins its column mate back to v. -/
structure TreeFrame (w : u.Samples K C) (v : I) where
  L : I → SeqMat w.Sizes
  base : L v = 1
  /-- Removing the closing link leaves a chain on the block indices. -/
  path : ∀ i, ∃ n, n ≤ Fintype.card I - 1 ∧ w.FrequencyPath v i n (L i)
  rows : ∀ i, L (u.row.mate i) = L i
  columns : ∀ i, i ≠ v → u.col.mate i ≠ v →
    w.rightFrom (u.col.mate i) (L (u.col.mate i)) = w.rightFrom i (L i)

end StrongAdditivity.Regulation.Samples
