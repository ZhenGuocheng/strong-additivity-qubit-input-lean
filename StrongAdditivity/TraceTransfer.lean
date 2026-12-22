import StrongAdditivity.TracePair
import StrongAdditivity.PinchingSequence

/-! # Stability of the trace norm commutator under Hilbert–Schmidt approximation -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A] {X Y Z D V : CMatrix A} {b : ℝ}

theorem comm_trace_transfer (X Y Z V : CMatrix A) :
    traceNorm (commMat Z V) ≤ traceNorm (commMat X Y) +
      2 * HS (Z-X) * HS V + 2 * HS X * HS (V-Y) := by
  have he : commMat Z V = commMat X Y + commMat (Z-X) V + commMat X (V-Y) := by
    simp only [commMat,Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [he]
  exact (traceNorm_add_le _ _).trans (add_le_add
    ((traceNorm_add_le _ _).trans (add_le_add le_rfl (traceNorm_comm _ _)))
    (traceNorm_comm _ _))

open Filter DecayScale
variable {B : ℕ → Type} [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
    {s : DecayScale} {L R M N : SeqMat B} {P : SeqPinch B}

theorem trace_transfer (hh : s.Fast (fun j => traceNorm (commMat (L j) (R j))))
    (hl : s.HSBound L) (hn : s.HSBound N)
    (h₁ : s.Near L M) (h₂ : s.Near R N) :
    s.Fast (fun j => traceNorm (commMat (M j) (N j))) := by
  have he := Moderate.const s 2
  have hf := (he.mul_fast h₁.symm).mul_mod hn
  have hg := (he.mul hl).mul_fast h₂.symm
  apply ((hh.add hf).add hg).of_bound
  exact Eventually.of_forall fun j =>
    (abs_of_nonneg (traceNorm_nonneg _)).trans_le (comm_trace_transfer _ _ _ _)

end StrongAdditivity
