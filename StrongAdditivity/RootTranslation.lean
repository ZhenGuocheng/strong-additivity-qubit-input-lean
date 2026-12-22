import StrongAdditivity.TraceCommutation
import StrongAdditivity.GridSequence
import StrongAdditivity.RootGrid

/-! # A single logarithmic translation for the whole cycle and both unitary tests -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Frequency IntegralProbe Filter
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i k l : I} {τ σ : ℕ → ℝ} {P Q : SeqMat w.Sizes} {m : LinkKind} {a b c : ℝ}
variable {v d e f g : I} {n : ℕ}
variable [DecidableEq I] [Nonempty I] [DecidableEq E] {o : Ordering u}

namespace TreeFrame
variable (T : w.TreeFrame v)

def tests : I ⊕ Bool → SeqMat w.Sizes
  | .inl i => T.H i
  | .inr true => T.U * T.H v
  | .inr false => T.H v * T.U

omit [DecidableEq I] [Nonempty I] [DecidableEq E] in
theorem H_bound (i : I) : w.scale.HSBound (T.H i) := by
  unfold DecayScale.HSBound
  simp_rw [T.H_hs]
  exact w.block_hs i

omit [DecidableEq I] [Nonempty I] [DecidableEq E] in
theorem H_self (i : I) : seqAdj (T.H i) = T.H i := by
  funext j
  rw [seqAdj,H_frame,← inFrame_adjoint,(leftRoot_herm _).eq]

omit [DecidableEq I] [Nonempty I] [DecidableEq E] in
theorem tests_bound (a : I ⊕ Bool) : w.scale.HSBound (T.tests a) := by
  rcases a with i|(_|_)
  · exact T.H_bound i
  · apply (DecayScale.Moderate.mul (T.U_unit.poly w.scale) (T.H_bound v)).of_bound
    exact Eventually.of_forall fun j =>
      (abs_of_nonneg (HS_nonneg _)).trans_le (HS_mul_right _ _)
  · exact (T.H_bound v).left (T.U_unit.poly w.scale)

theorem tests_energy (h : CycleData u K C a) (ha : a ≤ 1/2)
    (hm : Maximizing w o c) (hc : SingleCycle u.row u.col) (i : I ⊕ Bool) :
    w.scale.Fast (fun j => logEnergy (T.basis v j) (logs w v j) (T.tests i j)) := by
  rcases i with i|(_|_)
  · exact T.logbins h ha hm hc v i
  · exact (T.weighted_logbins h ha hm hc).2
  · exact (T.weighted_logbins h ha hm hc).1

def mesh (w : u.Samples K C) (j : ℕ) := √(w.scale.x j)

def partition (t : ℕ → ℝ) : SeqPinch w.Sizes :=
  gridSequence (T.basis v) (logs w v) (mesh w) (fun j => rootValue (mesh w j)) t

theorem translation (h : CycleData u K C a) (ha : a ≤ 1/2)
    (hm : Maximizing w o c) (hc : SingleCycle u.row u.col) :
    ∃ t : ℕ → ℝ, (∀ j, t j ∈ Set.Ico 0 1) ∧
      ∀ i, w.scale.Near (T.tests i) ((T.partition t).pin (T.tests i)) := by
  have hi : w.scale.Moderate (fun j => (mesh w j)⁻¹) := by
    simp only [mesh,← Real.sqrt_inv]
    exact (DecayScale.Moderate.inv_scale w.scale).sqrt
  exact log_grid (fun j => rootValue (mesh w j)) (fun j => Real.sqrt_pos.mpr (w.scale.pos j))
    (fun j => Real.sqrt_le_one.mpr (w.scale.small j)) hi T.tests_bound
    (T.tests_energy h ha hm hc)

end TreeFrame

end StrongAdditivity.Regulation.Samples
