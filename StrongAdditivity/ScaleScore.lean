import StrongAdditivity.ScaleWeights
import StrongAdditivity.GainMap
import StrongAdditivity.PenaltySplit
import StrongAdditivity.ShiftedCost

/-! # A finite sum of orthogonal gains with a shifted Hermitian cost -/

noncomputable section
namespace StrongAdditivity.Regulation
open Matrix QIT

variable {I B E A : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] (u : Regulation I)
    {K : I → Matrix B E ℂ} (hk : OrthogonalMap K (fun _ => 1)) {C : CMatrix I}

def sideMap (m : Matching I) (k : ℕ) (i : I) : GainMap I :=
  GainMap.pair (m.ne i).symm (pow_nonneg u.p_pos.le k) (pow_le_one₀ u.p_pos.le u.small.le)

def component : Label I → GainMap I
  | none => GainMap.full K hk
  | some (true,k,i) => u.sideMap u.row k i
  | some (false,k,i) => (u.sideMap u.col k i).adj

def sumGain (N : ℕ) (f : GainMap I → ℝ) :=
  ∑ s ∈ labels I N, u.coeffWeight s * f (u.component hk s)

def shifted (C : CMatrix I) (c : ℝ) (N : ℕ) :=
  C + (c + u.ε * (2 * u.phiWeight N)) • (1 : CMatrix I)

omit [Fintype I] in
theorem shifted_hermitian (hc : C.IsHermitian) (c : ℝ) (N : ℕ) :
    (u.shifted C c N).IsHermitian := by
  simp [shifted,Matrix.IsHermitian,hc.eq]

theorem sideMap_value (m : Matching I) (N : ℕ) (Y : I → CMatrix A) :
    ∑ k ∈ Finset.range N, ∑ i, u.ε * (u.q^k)⁻¹ * (u.sideMap m k i).value Y =
      u.ε * u.sideGain m N Y := by
  rw [sideGain,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc,Finset.mul_sum]
  rfl

theorem sum_value (N : ℕ) (Y : I → CMatrix A) :
    u.sumGain hk N (fun S => S.value Y) =
      (G (combine K Y) - ∑ i, G (Y i)) +
        (u.ε * u.sideGain u.row N Y + u.ε * u.sideGain u.col N (adjBlocks Y)) := by
  rw [sumGain,sum_labels]
  simp only [coeffWeight,component,GainMap.value_adj,one_mul]
  rw [GainMap.value_full,sideMap_value,sideMap_value]

theorem split_score (C : CMatrix I) (c : ℝ) (N : ℕ) (Y : I → CMatrix A) :
    u.score K C N Y - c * tupleMass Y =
      u.sumGain hk N (fun S => S.value Y) - (blockCost (u.shifted C c N) Y).re := by
  rw [score,penalty_split,sum_value]
  have h := J₀_shift_cost K C (c + u.ε * (2 * u.phiWeight N)) Y
  unfold J₀ at *
  rw [shifted]
  linarith only [h]

end StrongAdditivity.Regulation
