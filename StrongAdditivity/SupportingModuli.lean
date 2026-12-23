import StrongAdditivity.SupportGain

/-! # A diagonal cost enforcing the six prescribed moduli -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

/-- The scalar objective with a supporting cost has maximum zero, attained
at the signed square root with the prescribed moduli. -/
theorem supporting_scalar (p : Law Slot) (hp : ∀ i, 0 < p i) :
    ∃ d : Slot → ℝ, charge (diagC d) (signedRoot p).state.matrix = signedGain p ∧
      scalarObjective sixIso (diagC d) (signedRoot p) = 0 ∧
        ∀ z, scalarObjective sixIso (diagC d) z ≤ 0 := by
  obtain ⟨L,hpL,hL⟩ := support_gain (p := p.weight) hp
  rw [gainAt_zero] at hpL
  let d := fun i => L (Pi.single i 1)
  have hc (z : PureVector Slot) : charge (diagC d) z.state.matrix = L (diagProb z.state).weight :=
    charge_functional L z.state
  have he : charge (diagC d) (signedRoot p).state.matrix = signedGain p := by
    rw [hc,signedRoot_diag,hpL]
  refine ⟨d,he,?_,?_⟩
  · rw [scalarObjective,signedRoot_diag,he,signedGain]
    ring
  · intro z
    have hl := hL (diagProb z.state).weight (diagProb z.state).nonneg
    rw [gainAt_zero,signedGain] at hl
    rw [scalarObjective,hc]
    linarith only [signed_phase_minimum z,hl]

variable {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

theorem positive_blocks (hs : SixBlockEstimate)
    (y : PureVector (Slot × (D × F))) (hy : ∀ i, 0 < outcome y i) :
    blockObjective sixIso 0 y ≤ gainAt 0 (outcome y).weight := by
  obtain ⟨d,he,_,hmax⟩ := supporting_scalar (outcome y) hy
  obtain ⟨z,hz⟩ := hs y d
  have hb : blockObjective sixIso (diagC d) y ≤ 0 := hz.trans (hmax z)
  rw [charge_diag,signedRoot_diag] at he
  rw [blockObjective,charge_diag,diag_eq_outcome,he] at hb
  rw [blockObjective,gainAt_zero]
  simpa [charge] using (sub_nonpos.mp hb)

end Six

end StrongAdditivity
