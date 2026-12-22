import StrongAdditivity.FrequencyBridge

/-! # Compositions, reversed paths and simultaneous translations of the frequencies -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Frequency Filter
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i k l : I} {τ σ : ℕ → ℝ} {P Q : SeqMat w.Sizes} {m : LinkKind} {a b c : ℝ}
variable {n r : ℕ}

def BoundedFreq (τ : ℕ → ℝ) := ∃ b : ℝ, ∀ j, |τ j| ≤ b

theorem BoundedFreq.zero : BoundedFreq 0 :=
  ⟨0,fun _ => (abs_zero).le⟩

theorem BoundedFreq.add (h : BoundedFreq τ) (g : BoundedFreq σ) : BoundedFreq (τ+σ) := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨c,hc⟩ := g
  exact ⟨b+c,fun j => (abs_add_le _ _).trans (add_le_add (hb j) (hc j))⟩

/-- The number of links is fixed. At each link the frequency may vary with the stage. -/
inductive FrequencyPath (w : u.Samples K C) : I → I → ℕ → SeqMat w.Sizes → Prop where
  | nil (i : I) : FrequencyPath w i i 0 1
  | step (m : LinkKind) (i : I) (τ : ℕ → ℝ) (ht : BoundedFreq τ) :
      FrequencyPath w i (neighbor u m i) 1 (w.propagator m (neighbor u m i) i τ)
  | comp {i k l : I} {r n : ℕ} {Q P : SeqMat w.Sizes}
      (hq : FrequencyPath w k l r Q) (hp : FrequencyPath w i k n P) :
      FrequencyPath w i l (r+n) (Q*P)

namespace FrequencyPath

theorem unit (h : w.FrequencyPath i k n P) : UnitarySeq P := by
  induction h with
  | nil => exact .one _
  | step => exact w.propagator_unit _ _ _ _
  | comp _ _ ih ih' => exact ih.mul ih'

theorem reverse (h : w.FrequencyPath i k n P) : w.FrequencyPath k i n (seqAdj P) := by
  induction h with
  | nil i =>
    rw [show seqAdj (1 : SeqMat w.Sizes) = 1 from funext fun _ => Matrix.conjTranspose_one]
    exact .nil i
  | step m i τ ht =>
    rw [← propagator_reverse]
    have he := step (w := w) m (neighbor u m i) τ ht
    rwa [reverse_neighbor] at he
  | comp _ _ ih ih' =>
    rw [seqAdj_mul,Nat.add_comm]
    exact ih'.comp ih

theorem shift (h : w.FrequencyPath i k n P) (hs : BoundedFreq σ) :
    w.FrequencyPath i k n (powers (w.block k) σ * P * powers (w.block i) (-σ)) := by
  induction h with
  | nil i =>
    rw [mul_one,← powers_add,add_neg_cancel,powers_zero]
    exact .nil _
  | step m i τ ht =>
    have he := step (w := w) m i (σ+τ) (hs.add ht)
    simp only [propagator,powers_add,neg_add_rev,mul_assoc] at he ⊢
    exact he
  | @comp i k l r n Q P hq hp ih ih' =>
    have he := ih.comp ih'
    simp only [mul_assoc] at he ⊢
    rw [← mul_assoc (powers _ (-σ)) (powers _ σ),powers_cancel,one_mul] at he
    exact he

end FrequencyPath

end StrongAdditivity.Regulation.Samples
