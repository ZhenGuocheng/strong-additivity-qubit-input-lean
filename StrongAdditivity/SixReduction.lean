import StrongAdditivity.EdgeSplit
import StrongAdditivity.DiagonalTests

/-! # Separation at the six prescribed moduli -/

noncomputable section
namespace StrongAdditivity
open QIT

variable {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

/-- Lemma S1(ii). Only real diagonal costs are tested. -/
def SixBlockEstimate : Prop :=
  ∀ {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    (y : PureVector (Slot × (D × F))), DiagonalDominance sixIso y

def phaseMinimum : Prop :=
  ∀ x : PureVector Slot, signal sixIso.outputChannel (signedRoot (diagProb x.state)) ≤
    signal sixIso.outputChannel x

def signedGain (p : Law Slot) := shannon p - signal sixIso.outputChannel (signedRoot p)

/-- Jensen form of concavity on the probability simplex. -/
def SixConcavity : Prop :=
  ∀ {J : Type} [Fintype J] (w : Law J) (q : J → Law Slot) (p : Law Slot),
    (∑ j, w j • (q j).weight) = p.weight → ∑ j, w j * signedGain (q j) ≤ signedGain p

theorem six_of_scalar (hs : SixBlockEstimate) (hp : phaseMinimum) (hc : SixConcavity)
    (y : PureVector (Slot × (D × F))) : SixBound y := by
  obtain ⟨J, inst, w, z, hz, ht⟩ := diagonal_ensemble sixIso y (hs y)
  let q := fun j => diagProb (z j).state
  have hh := hc w q (outcome y) hz
  have hb : ∑ j, w j * -signedGain (q j) ≤ ∑ j, w j * scalarLoss sixIso (z j) := by
    apply w.mean_mono
    intro j _
    rw [signedGain, neg_sub, scalarLoss]
    exact sub_le_sub (hp (z j)) le_rfl
  simp only [mul_neg, Finset.sum_neg_distrib] at hb
  rw [signedGain] at hh
  unfold SixBound
  linarith

theorem strong_scaled_of_scalar (hs : SixBlockEstimate) (hp : phaseMinimum) (hc : SixConcavity)
    (d : Tri → ℝ) (hd : ∀ i, 0 < d i)
    (ω : State ((Tri × Tri) × (D × F)))
    (h : supp ω.marginalA ≤ (EdgeWeights.scaled d hd).frame.matrix.mulVecLin.range) :
    StrongBound ω := strong_scaled_of_six d hd (six_of_scalar hs hp hc) ω h

end StrongAdditivity
