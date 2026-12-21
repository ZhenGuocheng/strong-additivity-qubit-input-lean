import StrongAdditivity.RootTrace
import StrongAdditivity.NearSequence

/-! # Rapid commutation with a square root from a weighted double commutator -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT Filter Topology
open scoped MatrixOrder ComplexOrder

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X M : SeqMat A}

def rootSeq (X : SeqMat A) : SeqMat A := fun j => leftRoot (X j)

def gradSeq (X M : SeqMat A) : SeqMat A := fun j => commMat (logLeft (X j)) (M j)

theorem root_seq (hu : ∀ j, IsUnit (X j)) (hx : s.Moderate fun j => HS (X j))
    (he : s.Near (gradSeq X M * seqAdj M * X) (seqAdj M * gradSeq X M * X)) :
    s.Near (rootSeq X * M) (M * rootSeq X) := by
  apply DecayScale.Fast.of_sq
  apply (hx.mul_fast he).of_bound
  refine Eventually.of_forall fun j => ?_
  let J := commMat (logLeft (X j)) (M j)
  let K := commMat (leftRoot (X j)) (M j)
  let W := J * (M j)ᴴ - (M j)ᴴ * J
  change |HS K ^ 2| ≤ HS (X j) * HS (J * (M j)ᴴ * X j - (M j)ᴴ * J * X j)
  rw [abs_of_nonneg (sq_nonneg _),HS_sq,← Matrix.sub_mul]
  have hh : 4 * hsSq K ≤ ip (X j) (W * X j) := root_trace (hu j) _
  refine le_trans ?_ ((le_abs_self _).trans (ip_bound (X j) (W * X j)))
  linarith only [hh,hsSq_nonneg K]

omit [∀ j, DecidableEq (A j)] in
theorem DecayScale.Near.neg {Y Z : SeqMat A} (h : s.Near Y Z) : s.Near (-Y) (-Z) := by
  rw [Near,neg_sub_neg]
  exact h.symm

theorem seqAdj_unit (hu : ∀ j, IsUnit (X j)) : ∀ j, IsUnit (seqAdj X j) :=
  fun j => (hu j).star

omit [∀ j, DecidableEq (A j)] in
theorem adj_moderate (hx : s.Moderate fun j => HS (X j)) :
    s.Moderate fun j => HS (seqAdj X j) := by simpa only [seqAdj,HS_adj] using hx

end StrongAdditivity
