import StrongAdditivity.TreeGauge
import StrongAdditivity.LoopRoot

/-! # The two loops giving global commutation in common coordinates -/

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

omit [DecidableEq I] [Nonempty I] [DecidableEq E] in
theorem mixed_path (e f : I) (ht : BoundedFreq τ) :
    ∃ n, w.FrequencyPath v v n (T.flowAt e τ * T.flowAt f (-τ)) := by
  obtain ⟨_,_,he⟩ := T.path e
  obtain ⟨_,_,hf⟩ := T.path f
  have hh := he.reverse.comp (((he.comp hf.reverse).shift ht).comp hf)
  simp only [flowAt,seqConj,seqAdj_adj,mul_assoc] at hh ⊢
  exact ⟨_,hh⟩

omit [DecidableEq I] [Nonempty I] [DecidableEq E] in
theorem own_flow (i : I) (τ : ℕ → ℝ) : T.flowAt i τ * T.H i = T.H i * T.flowAt i τ := by
  rw [flowAt,H,← (T.unit i).adj.conj_mul,← (T.unit i).adj.conj_mul,
    powers_root (w.block_unit i)]

omit [DecidableEq I] [Nonempty I] [DecidableEq E] in
theorem flow_unit (i : I) (τ : ℕ → ℝ) : UnitarySeq (T.flowAt i τ) :=
  ((T.unit i).adj.mul (powers_unit _ _)).mul (T.unit i).adj.adj

theorem at_vertex (h : CycleData u K C a) (ha : a ≤ 1/2)
    (hm : Maximizing w o c) (hc : SingleCycle u.row u.col)
    (hp : w.FrequencyPath v v n P) (f : I) :
    w.scale.Near (T.H f * P) (P * T.H f) := by
  obtain ⟨_,_,hf⟩ := T.path f
  have hh := (hf.comp (hp.comp hf.reverse)).commroot h ha hm hc
  have hh' := hh.conj (T.unit f).adj
  rw [(T.unit f).adj.conj_mul,(T.unit f).adj.conj_mul _ (rootSeq (w.block f))] at hh'
  have he : seqConj (seqAdj (T.L f)) (T.L f * (P * seqAdj (T.L f))) = P := by
    rw [seqConj,seqAdj_adj,← mul_assoc,(T.unit f).left,one_mul,mul_assoc,(T.unit f).left,mul_one]
  rwa [he] at hh'

theorem globalcomm (h : CycleData u K C a) (ha : a ≤ 1/2)
    (hm : Maximizing w o c) (hc : SingleCycle u.row u.col)
    (e f : I) (ht : BoundedFreq τ) :
    w.scale.Near (T.H f * T.U) (T.U * T.H f) ∧
    w.scale.Near (T.H f * T.flowAt e τ) (T.flowAt e τ * T.H f) := by
  obtain ⟨_,hu⟩ := T.closing_path
  obtain ⟨_,hp⟩ := T.mixed_path e f ht
  refine ⟨T.at_vertex h ha hm hc hu f,?_⟩
  have hh := T.at_vertex h ha hm hc hp f
  rw [mul_assoc (T.flowAt e τ),T.own_flow,← mul_assoc,← mul_assoc] at hh
  have hr := hh.right ((T.flow_unit f (-τ)).adj.poly _)
  rwa [mul_assoc,mul_assoc (T.flowAt e τ * T.H f),(T.flow_unit f (-τ)).right,
    mul_one,mul_one] at hr

end TreeFrame

end StrongAdditivity.Regulation.Samples
