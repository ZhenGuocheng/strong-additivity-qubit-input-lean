import StrongAdditivity.FrequencySequence
import StrongAdditivity.FrequencyBound

/-! # Uniform relative-unitary transport across a logarithmic link -/

noncomputable section
namespace StrongAdditivity.Frequency
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Filter
variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {L H M N R X Y : SeqMat A} {τ : ℕ → ℝ} {b : ℝ}

def relative (Y X : SeqMat A) (τ : ℕ → ℝ) := powers Y τ * powers X (-τ)

theorem relative_unit (Y X : SeqMat A) (τ : ℕ → ℝ) : UnitarySeq (relative Y X τ) :=
  (powers_unit Y τ).mul (powers_unit X (-τ))

theorem relative_reverse (X Y : SeqMat A) (τ : ℕ → ℝ) :
    seqAdj (relative Y X τ) = relative X Y τ := by
  rw [relative,seqAdj_mul,powers_adj,powers_adj,neg_neg,relative]

theorem relative_diff (h : LogLink s X Y L) (ht : ∀ j, |τ j| ≤ b) :
    s.Near (relative X Y τ * rootSeq Y) (waves L τ * rootSeq Y) := by
  have hb := DecayScale.Moderate.const s b
  have hk := DecayScale.Moderate.const s (4*(1+b))
  have hr := (DecayScale.Moderate.inv_scale s).sqrt
  have he := h.smooth
  rw [h.diff] at he ⊢
  apply (hb.mul_fast (hr.mul_fast (hk.mul_fast he))).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (HS_nonneg _)]
  exact interval_bound (h.source j) (h.target j) (s.pos j) (h.upper j) (ht j)

theorem commute_source (h : LogLink s X Y L) (ht : ∀ j, |τ j| ≤ b)
    (hm : s.Poly M) (hn : s.Poly N) (hr : s.Poly R)
    (he : M * rootSeq X = rootSeq X * R)
    (hnm : s.Near (M * rootSeq X) (N * rootSeq X))
    (hc : s.Near (L*M*rootSeq X) (M*L*rootSeq X))
    (hd : s.Near (relative Y X τ * rootSeq X) (waves L (-τ) * rootSeq X)) :
    s.Near (relative Y X τ * M * rootSeq X) (N * relative Y X τ * rootSeq X) := by
  have ht' : ∀ j, |(-τ) j| ≤ b := fun j => by simpa using ht j
  have hu := h.log_bound.self
  have hv := (waves_unit hu (-τ)).poly s
  have hw := waves_near hu ht' h.smooth.symm
  have hb := waves_weighted hu ht' hm h.smooth hc
  have hm' : s.Near (relative Y X τ * M * rootSeq X) (waves L (-τ) * M * rootSeq X) := by
    rw [mul_assoc,mul_assoc,he,← mul_assoc,← mul_assoc]
    exact hd.right hr
  refine hm'.trans (hb.trans ?_)
  rw [mul_assoc,mul_assoc]
  refine (hw.left hm).trans ?_
  rw [← mul_assoc]
  refine (hnm.right hv).trans ?_
  rw [mul_assoc]
  exact (hw.symm.trans hd.symm).left hn

theorem link_transport (h : LogLink s X Y L) (h' : LogLink s Y X (-L)) (ht : ∀ j, |τ j| ≤ b)
    (hm : s.Poly M) (hn : s.Poly N) (hr : s.Poly R)
    (he : M * rootSeq X = rootSeq X * R)
    (hnm : s.Near (M * rootSeq X) (N * rootSeq X))
    (hc : s.Near (L*M*rootSeq X) (M*L*rootSeq X)) :
    s.Near (relative Y X τ * M * rootSeq X) (N * relative Y X τ * rootSeq X) := by
  apply commute_source h ht hm hn hr he hnm hc
  rw [← waves_neg L]
  exact relative_diff h' ht

end StrongAdditivity.Frequency
