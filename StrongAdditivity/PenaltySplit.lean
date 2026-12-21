import StrongAdditivity.RowGain
import StrongAdditivity.PeakRepair

/-! # Ordered pairs and the scalar cost contributed by the penalty -/

noncomputable section
namespace StrongAdditivity.Regulation
open Matrix QIT

variable {I D F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] (u : Regulation I)

def phiWeight (N : ℕ) : ℝ := ∑ k ∈ Finset.range N, (u.q^k)⁻¹ * phi (u.p^k)

def sideGain (m : Matching I) (N : ℕ) (Y : I → Matrix D F ℂ) :=
  ∑ k ∈ Finset.range N, (u.q^k)⁻¹ *
    ∑ i, blockGain (rowLink i (m.mate i) (u.p^k)) (linkWeights i (m.mate i) (u.p^k)) Y

omit [DecidableEq F] in
theorem side_split (m : Matching I) (N : ℕ) (Y : I → Matrix D F ℂ) :
    u.side m N Y = u.sideGain m N Y - u.phiWeight N * tupleMass Y := by
  let X := fun i => Y i * (Y i)ᴴ
  have h := m.expand_ordered N (fun k => (u.q^k)⁻¹)
    (fun k A B => mixGain A (u.p^k • B)) X
  rw [side,show m.sumPairs (linkPenalty u.p u.q N) (fun i => Y i * (Y i)ᴴ) = _ from h]
  rw [sideGain,phiWeight,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [X,rowLink_gain _ _ (pow_nonneg u.p_pos.le k) Y,
    Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [m.sum_mate (fun i => hsSq (Y i)), tupleMass_eq]
  simp only [HS_sq]
  ring

theorem penalty_split (N : ℕ) (Y : I → Matrix D F ℂ) :
    u.penalty N Y = u.sideGain u.row N Y + u.sideGain u.col N (adjBlocks Y) -
      2 * u.phiWeight N * tupleMass Y := by
  rw [penalty,side_split,side_split,tupleMass_adj]
  ring

end StrongAdditivity.Regulation
