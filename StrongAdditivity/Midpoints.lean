import StrongAdditivity.RefineGrid

/-! # An additional rounded observable preserving the previous partitions -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Filter DecayScale
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y H G Z V D : SeqMat A} {P : SeqPinch A}
variable {I : Type} {M N F : I → SeqMat A} {δ : ℕ → ℝ}
variable {S : Finset I}

/-- N records the pinched inputs. F records the midpoints already chosen on S. -/
structure Midpoints (s : DecayScale) (D : SeqMat A) (M : I → SeqMat A) (δ : ℕ → ℝ)
    (S : Finset I) (N F : I → SeqMat A) : Prop where
  residual : CentralFamily s D N
  near : ∀ i, s.Near (M i * D) (N i * D)
  contract : ∀ i j, ‖N i j‖ ≤ ‖M i j‖
  error : ∀ i ∈ S, ∀ j, ‖N i j - F i j‖ ≤ δ j / 2
  herm : ∀ i ∈ S, seqAdj (F i) = F i
  weight : ∀ i ∈ S, D * F i = F i * D
  cross : ∀ i ∈ S, ∀ k, F i * N k = N k * F i
  pair : ∀ i ∈ S, ∀ k ∈ S, F i * F k = F k * F i

namespace Midpoints
variable (h : Midpoints s D M δ S N F)
include h

theorem step [Fintype I] (hδ : ∀ j, 0 < δ j) (hi : s.Moderate (fun j => (δ j)⁻¹))
    [DecidableEq I] (k : I) :
    ∃ N' F' : I → SeqMat A, Midpoints s D M δ (insert k S) N' F' := by
  obtain ⟨P,hk,hf,hD,he,hg⟩ := h.residual.refine_grid hδ hi k
  let F' : I → SeqMat A := fun i => if i = k then P.rounded else F i
  have h₀ : F' k = P.rounded := ite_eq_left rfl
  have h₁ {i : I} (hi : i ≠ k) : F' i = F i := ite_eq_right hi
  have ht {i : I} (hi : i ∈ S) : P.pin (F i) = F i := hf _ (h.cross i hi k).symm
  have hu {i : I} (hi : i ∈ S) : P.rounded * F i = F i * P.rounded :=
    SeqPinch.commute (ht hi)
  have hm {i : I} (hi : i ∈ insert k S) (hn : i ≠ k) : i ∈ S :=
    (Finset.mem_insert.mp hi).resolve_left hn
  refine ⟨_,F',hg,fun i => (h.near i).trans (he i),fun i j =>
    ((P j).cut_norm (N i j)).trans (h.contract i j),?_,?_,?_,?_,?_⟩
  · intro i hs j
    by_cases hn : i = k
    · subst i
      rw [h₀,hf _ rfl]
      exact hk j
    · have hx := hm hs hn
      rw [h₁ hn]
      have ht' := congrFun (ht hx) j
      have hl := (P j).cut_norm (N i j - F i j)
      rw [(P j).cut_sub] at hl
      change (P j).cut (F i j) = F i j at ht'
      rw [ht'] at hl
      exact hl.trans (h.error i hx j)
  · intro i hs
    by_cases hn : i = k
    · rw [hn,h₀,P.rounded_adj]
    · rw [h₁ hn,h.herm i (hm hs hn)]
  · intro i hs
    by_cases hn : i = k
    · rw [hn,h₀,SeqPinch.commute hD]
    · rw [h₁ hn,h.weight i (hm hs hn)]
  · intro i hs l
    by_cases hn : i = k
    · rw [hn,h₀,P.comm]
    · rw [h₁ hn]
      exact P.preserve (ht (hm hs hn)) (h.cross i (hm hs hn) l)
  · intro i hs l hl
    by_cases hn : i = k <;> by_cases hr : l = k
    · rw [hn,hr]
    · rw [hn,h₀,h₁ hr,hu (hm hl hr)]
    · rw [hr,h₀,h₁ hn,hu (hm hs hn)]
    · rw [h₁ hn,h₁ hr,h.pair i (hm hs hn) l (hm hl hr)]

end Midpoints

end StrongAdditivity
