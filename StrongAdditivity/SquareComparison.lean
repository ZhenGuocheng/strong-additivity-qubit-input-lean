import StrongAdditivity.PinchingSequence

/-! # Transferring two-sided Hilbert–Schmidt errors by Gram comparison -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Filter DecayScale
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y H G Z V D : SeqMat A} {P : SeqPinch A}

structure DecayScale.SquareLE (s : DecayScale) (H G : SeqMat A) : Prop where
  left_self : seqAdj H = H
  right_self : seqAdj G = G
  bound : ∃ b : ℕ → ℝ, s.Moderate b ∧ (∀ j, 0 ≤ b j) ∧
    ∀ j, H j * H j ≤ b j • (G j * G j)

namespace DecayScale.SquareLE

theorem trans (h : s.SquareLE H G) (g : s.SquareLE G D) : s.SquareLE H D := by
  obtain ⟨b,hb,hp,he⟩ := h.bound
  obtain ⟨c,hc,hq,hf⟩ := g.bound
  refine ⟨h.left_self,g.right_self,_,hb.mul hc,fun j => mul_nonneg (hp j) (hq j),fun j => ?_⟩
  rw [mul_smul]
  exact (he j).trans (smul_le_smul_of_nonneg_left (hf j) (hp j))

omit [∀ j, DecidableEq (A j)] in
theorem gram (h : s.SquareLE H G) :
    ∃ b : ℕ → ℝ, s.Moderate b ∧ (∀ j, 0 ≤ b j) ∧
      ∀ j, (H j)ᴴ * H j ≤ b j • ((G j)ᴴ * G j) := by
  obtain ⟨b,hb,hp,he⟩ := h.bound
  refine ⟨b,hb,hp,fun j => ?_⟩
  change seqAdj H j * H j ≤ _ • (seqAdj G j * G j)
  rw [h.left_self,h.right_self]
  exact he j

theorem right (h : s.SquareLE H G) (he : s.Near (X * G) (Y * G)) :
    s.Near (X * H) (Y * H) := by
  obtain ⟨b,hb,hp,hg⟩ := h.bound
  rw [Near,← sub_mul] at he ⊢
  apply Fast.of_sq
  have he' : s.Fast (fun j => HS (((X-Y)*G) j)) := he
  apply (hb.mul_fast (he'.mul he')).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (sq_nonneg _),← sq,Pi.mul_apply,Pi.mul_apply,HS_sq,HS_sq,hsSq_right,hsSq_right]
  have heh : (H j)ᴴ = H j := congrFun h.left_self j
  have heg : (G j)ᴴ = G j := congrFun h.right_self j
  rw [heh,heg,← trPair_smul]
  exact trPair_mono (posSemidef_conjTranspose_mul_self _).nonneg (hg j)

theorem left (h : s.SquareLE H G) (he : s.Near (G * X) (G * Y)) :
    s.Near (H * X) (H * Y) := by
  have ha := he.adj
  rw [seqAdj_mul,seqAdj_mul,h.right_self] at ha
  have hh := (h.right ha).adj
  rwa [seqAdj_mul,seqAdj_mul,seqAdj_adj,seqAdj_adj,h.left_self] at hh

end DecayScale.SquareLE

end StrongAdditivity
