import StrongAdditivity.RoundOne
import StrongAdditivity.JointBasis

/-! # Iterating the weighted approximation and choosing the final eigenbasis -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {I : Type} {s : DecayScale} {H G : SeqMat A} {M N : I → SeqMat A}

namespace DecayScale

theorem joint_products (h : s.AlmostFamily G N) (he : ∀ i, ExactAt G N i)
    (j : ℕ) : ∃ U : BasisU (A j), ∃ d : I → A j → ℂ,
      ∀ i, inFrame U ((N i * G) j) = Matrix.diagonal (d i) := by
  let X : Option I → CMatrix (A j) := fun i => i.elim (G j) (fun l => N l j)
  have hm : ∀ i, (X i).IsHermitian := by
    rintro (_|i)
    · exact congrFun h.self j
    · exact congrFun (h.herm i) j
  have hc : ∀ i k, X i * X k = X k * X i := by
    rintro (_|i) (_|k)
    · rfl
    · exact congrFun (he k).1.symm j
    · exact congrFun (he i).1 j
    · exact congrFun ((he i).2 k) j
  obtain ⟨U,d,hd⟩ := joint_frame X hm hc
  refine ⟨U,fun i a => d (some i) a * d none a,fun i => ?_⟩
  change inFrame U (X (some i) * X none) = _
  rw [inFrame_mul,hd,hd,Matrix.diagonal_mul_diagonal]

namespace AlmostFamily
variable [Fintype I] (h : s.AlmostFamily H M)
include h

theorem round_set (S : Finset I) :
    ∃ G : SeqMat A, ∃ N : I → SeqMat A, s.AlmostFamily G N ∧ s.Near H G ∧
      (∀ i, s.Near (M i * H) (N i * G)) ∧ ∀ i ∈ S, ExactAt G N i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨H,M,h,.refl _ _,fun i => .refl _ _,by simp⟩
  | @insert k S _ ih =>
    obtain ⟨G,N,hg,he,hn,hs⟩ := ih
    obtain ⟨F,Q,hf,ht,hq,hk,hu⟩ := hg.round_one k
    refine ⟨F,Q,hf,he.trans ht,fun i => (hn i).trans (hq i),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hk
    · exact hu i (hs i hi)

theorem simultaneous :
    ∃ G : SeqMat A, ∃ N : I → SeqMat A, (∀ i, s.Near (M i * H) (N i * G)) ∧
      ∀ j, ∃ U : BasisU (A j), ∃ d : I → A j → ℂ,
        ∀ i, inFrame U ((N i * G) j) = Matrix.diagonal (d i) := by
  obtain ⟨G,N,hg,_,hn,hs⟩ := h.round_set Finset.univ
  exact ⟨G,N,hn,joint_products hg fun i => hs i (Finset.mem_univ _)⟩

end AlmostFamily
end DecayScale
end StrongAdditivity
