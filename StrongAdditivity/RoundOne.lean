import StrongAdditivity.AlmostFamily
import StrongAdditivity.FastPinching

/-! # Adding one exactly commuting observable -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {I : Type} {s : DecayScale} {H G : SeqMat A} {M N : I → SeqMat A}
open scoped Matrix.Norms.L2Operator

namespace DecayScale

def ExactAt (H : SeqMat A) (M : I → SeqMat A) (i : I) : Prop :=
  M i * H = H * M i ∧ ∀ k, M i * M k = M k * M i

namespace AlmostFamily
variable [Fintype I] (h : s.AlmostFamily H M)
include h

theorem partition (k : I) :
    ∃ P : SeqPinch A, (s.Fast fun j => ‖M k j - P.rounded j‖) ∧
      (∀ Z : SeqMat A, M k * Z = Z * M k → P.pin Z = Z) ∧
      s.Near H (P.pin H) ∧ ∀ i, s.Near (M i * H) (P.pin (M i) * P.pin H) := by
  let Y : Option I → SeqMat A := fun i => i.elim H (fun l => M l * H)
  have hb : ∀ i, s.HSBound (Y i) := by
    rintro (_|i)
    · exact h.bound
    · exact h.bound.left (h.control i).poly
  have hc : ∀ i, s.Near (M k * Y i) (Y i * M k) := by
    rintro (_|i)
    · exact (h.control k).root.symm
    · exact h.commute_test k i
  obtain ⟨P,he,hf,hg⟩ := fast_pinching (h.herm k) hb hc
  exact ⟨P,he,hf,hg none,fun i => P.on_product (h.control i).poly (hg none) (hg (some i))⟩

theorem round_one (k : I) :
    ∃ G : SeqMat A, ∃ N : I → SeqMat A, s.AlmostFamily G N ∧ s.Near H G ∧
      (∀ i, s.Near (M i * H) (N i * G)) ∧ ExactAt G N k ∧
      ∀ i, ExactAt H M i → ExactAt G N i := by
  classical
  obtain ⟨P,he,hf,hg,ht⟩ := h.partition k
  let N : I → SeqMat A := fun i => if i = k then P.rounded else P.pin (M i)
  have hk : N k = P.rounded := ite_eq_left rfl
  have hn (i : I) (hi : i ≠ k) : N i = P.pin (M i) := ite_eq_right hi
  have hp := (h.control k).poly.of_close he
  have ha (i : I) : s.Poly (N i) := by
    by_cases hi : i = k
    · rw [hi,hk]; exact hp
    · rw [hn i hi]; exact P.poly (h.control i).poly
  have hb (i : I) : seqAdj (N i) = N i := by
    by_cases hi : i = k
    · rw [hi,hk,P.rounded_adj]
    · rw [hn i hi]; exact P.self (h.herm i)
  have hd (i : I) : s.Near (M i * H) (N i * P.pin H) := by
    by_cases hi : i = k
    · rw [hi,hk]
      exact (small_action h.bound he).trans (hg.left hp)
    · rw [hn i hi]; exact ht i
  have hr : ExactAt (P.pin H) N k := by
    rw [ExactAt,hk]
    refine ⟨P.comm H,fun i => ?_⟩
    by_cases hi : i = k
    · rw [hi,hk]
    · rw [hn i hi,P.comm]
  refine ⟨P.pin H,N,h.transfer (P.bound h.bound) (P.self h.self) hb ha hg hd,hg,hd,hr,?_⟩
  intro i hi
  by_cases hik : i = k
  · rwa [hik]
  have hs := hf (M i) (hi.2 k).symm
  rw [ExactAt,hn i hik,hs]
  refine ⟨P.preserve hs hi.1,fun l => ?_⟩
  by_cases hl : l = k
  · rw [hl,← hs,hk,P.comm]
  · rw [hn l hl]
    exact P.preserve hs (hi.2 l)

end AlmostFamily
end DecayScale
end StrongAdditivity
