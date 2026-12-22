import StrongAdditivity.FamilyProbe
import StrongAdditivity.ModularTransport

/-! # Well-defined actions on row and column vertices in the weighted equivalence class -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Filter
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i k l : I} {τ σ : ℕ → ℝ} {P Q : SeqMat w.Sizes} {m : LinkKind} {a b c : ℝ}

theorem inv_root_seq (w : u.Samples K C) (i : I) :
    (rootSeq (w.block i))⁻¹ * rootSeq (w.block i) = 1 :=
  funext fun j => mul_eq_one_comm.mp (congrFun (w.root_inverse i) j)

theorem end_relative (H : w.EndAt i) :
    (rootSeq (w.block i))⁻¹ * H.L * rootSeq (w.block i) =
      polarSeq (w.block i) * H.R * seqAdj (polarSeq (w.block i)) := by
  have he : (rootSeq (w.block i))⁻¹ * w.block i = polarSeq (w.block i) := by
    conv_lhs => rhs; rw [← polar_left (w.block i)]
    rw [← mul_assoc,inv_root_seq,one_mul]
  have hf : w.block i * seqAdj (polarSeq (w.block i)) = rootSeq (w.block i) := by
    conv_lhs => lhs; rw [← polar_left (w.block i)]
    rw [mul_assoc,(polar_unit _).right,mul_one]
  conv_lhs => rhs; rw [← hf]
  rw [← mul_assoc,mul_assoc (rootSeq (w.block i))⁻¹ H.L,H.map,← mul_assoc,he]

theorem Compatible.representatives {H : w.Family} (hH : w.Compatible H) (i : I) :
    ∃ N W : w.Operators, w.LinkActions N W ∧ N i = (H i).L ∧
      ∀ k, w.scale.Near (N k * w.block k) ((H k).L * w.block k) := by
  obtain ⟨L,hl,hrow,he⟩ := hH.select_row i
  obtain ⟨R,hr,hcol,_⟩ := hH.select_col i
  refine ⟨fun j => (L j).L,fun j => (R j).R,?_,he,fun j => hl j⟩
  refine ⟨hrow,hcol,fun j => (L j).left,fun j => (R j).right,?_,?_⟩
  · intro j
    rw [end_relative (L j)]
    exact (((polar_unit _).poly _).mul (L j).right).mul ((polar_unit _).adj.poly _)
  · intro j
    rw [← (R j).map]
    exact (hl j).trans (hr j).symm

end StrongAdditivity.Regulation.Samples
