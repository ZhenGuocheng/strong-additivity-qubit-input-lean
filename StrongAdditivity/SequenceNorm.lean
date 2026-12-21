import StrongAdditivity.DualJump
import StrongAdditivity.HSProduct

/-! # Operator growth and Hilbert–Schmidt errors with varying matrix sizes -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT Filter Topology
open scoped Matrix.Norms.L2Operator

abbrev SeqMat (A : ℕ → Type) := (j : ℕ) → CMatrix (A j)

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]

def seqAdj (X : SeqMat A) : SeqMat A := fun j => (X j)ᴴ

omit [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] in
@[simp] theorem seqAdj_adj (X : SeqMat A) : seqAdj (seqAdj X) = X :=
  funext fun j => conjTranspose_conjTranspose (X j)

omit [∀ j, DecidableEq (A j)] in
theorem seqAdj_mul (X Y : SeqMat A) : seqAdj (X * Y) = seqAdj Y * seqAdj X :=
  funext fun _ => conjTranspose_mul _ _

omit [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] in
theorem seqAdj_sub (X Y : SeqMat A) : seqAdj (X - Y) = seqAdj X - seqAdj Y :=
  funext fun _ => conjTranspose_sub _ _

namespace DecayScale

def Poly (s : DecayScale) (X : SeqMat A) : Prop := s.Moderate fun j => ‖X j‖
def Tiny (s : DecayScale) (X : SeqMat A) : Prop := s.Fast fun j => HS (X j)
def Near (s : DecayScale) (X Y : SeqMat A) : Prop := s.Tiny (X-Y)

variable {s : DecayScale} {X Y Z : SeqMat A}

theorem Poly.one (s : DecayScale) : s.Poly (1 : SeqMat A) := by
  apply (Moderate.const s 1).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (norm_nonneg _)]
  change ‖(1 : CMatrix (A j))‖ ≤ 1
  rcases isEmpty_or_nonempty (A j) with h|h
  · rw [Subsingleton.elim (1 : CMatrix (A j)) 0,norm_zero]
    exact zero_le_one
  · exact (norm_one : ‖(1 : CMatrix (A j))‖ = 1).le

theorem Poly.adj (h : s.Poly X) : s.Poly (seqAdj X) := by
  have he (j : ℕ) : ‖seqAdj X j‖ = ‖X j‖ := norm_star _
  simpa only [Poly,he] using h

theorem Poly.mul (h : s.Poly X) (g : s.Poly Y) : s.Poly (X * Y) := by
  apply (Moderate.mul h g).of_bound
  exact Eventually.of_forall fun j =>
    (abs_of_nonneg (norm_nonneg _)).trans_le (norm_mul_le (X j) (Y j))

theorem Poly.add (h : s.Poly X) (g : s.Poly Y) : s.Poly (X + Y) := by
  apply (Moderate.add h g).of_bound
  exact Eventually.of_forall fun j =>
    (abs_of_nonneg (norm_nonneg _)).trans_le (norm_add_le (X j) (Y j))

theorem Poly.sub (h : s.Poly X) (g : s.Poly Y) : s.Poly (X - Y) := by
  apply (Moderate.add h g).of_bound
  exact Eventually.of_forall fun j =>
    (abs_of_nonneg (norm_nonneg _)).trans_le (norm_sub_le (X j) (Y j))

omit [∀ j, DecidableEq (A j)] in
theorem Tiny.zero (s : DecayScale) : s.Tiny (0 : SeqMat A) := by
  simpa only [Tiny,Pi.zero_apply,HS_zero] using Fast.zero s

omit [∀ j, DecidableEq (A j)] in
theorem Tiny.adj (h : s.Tiny X) : s.Tiny (seqAdj X) := by
  simpa only [Tiny,seqAdj,HS_adj] using h

omit [∀ j, DecidableEq (A j)] in
theorem Tiny.add (h : s.Tiny X) (g : s.Tiny Y) : s.Tiny (X + Y) := by
  apply (Fast.add h g).of_bound
  exact Eventually.of_forall fun j =>
    (abs_of_nonneg (HS_nonneg _)).trans_le (HS_add (X j) (Y j))

omit [∀ j, DecidableEq (A j)] in
theorem Tiny.sub (h : s.Tiny X) (g : s.Tiny Y) : s.Tiny (X - Y) := by
  apply (Fast.add h g).of_bound
  exact Eventually.of_forall fun j =>
    (abs_of_nonneg (HS_nonneg _)).trans_le (HS_sub (X j) (Y j))

theorem Tiny.left (h : s.Tiny X) (g : s.Poly Y) : s.Tiny (Y * X) := by
  apply (Moderate.mul_fast g h).of_bound
  exact Eventually.of_forall fun j =>
    (abs_of_nonneg (HS_nonneg _)).trans_le (HS_mul_left (Y j) (X j))

theorem Tiny.right (h : s.Tiny X) (g : s.Poly Y) : s.Tiny (X * Y) := by
  apply (Moderate.mul_fast g h).of_bound
  exact Eventually.of_forall fun j =>
    (abs_of_nonneg (HS_nonneg _)).trans_le (HS_mul_right (X j) (Y j))

end DecayScale
end StrongAdditivity
