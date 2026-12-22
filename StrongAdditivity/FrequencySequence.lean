import StrongAdditivity.FrequencyCommutator
import StrongAdditivity.ExponentialStep
import StrongAdditivity.PolarSequence

/-! # Imaginary powers on sequences with changing dimensions -/

noncomputable section
namespace StrongAdditivity.Frequency
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Filter
variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {L H M N X Y : SeqMat A} {τ : ℕ → ℝ} {b : ℝ}

def waves (L : SeqMat A) (τ : ℕ → ℝ) : SeqMat A := fun j => flow (L j) (τ j)
def powers (X : SeqMat A) (τ : ℕ → ℝ) := waves (seqLogL X) τ

theorem waves_unit (hl : seqAdj L = L) (τ : ℕ → ℝ) : UnitarySeq (waves L τ) :=
  ⟨funext fun j => (flow_unit (congrFun hl j) (τ j)).1,
   funext fun j => (flow_unit (congrFun hl j) (τ j)).2⟩

theorem waves_adj (hl : seqAdj L = L) (τ : ℕ → ℝ) : seqAdj (waves L τ) = waves L (-τ) :=
  funext fun j => flow_adj (congrFun hl j) (τ j)

theorem waves_neg (L : SeqMat A) (τ : ℕ → ℝ) : waves (-L) τ = waves L (-τ) := by
  funext j
  simp [waves,flow]

theorem log_self (X : SeqMat A) : seqAdj (seqLogL X) = seqLogL X :=
  funext fun j => (logLeft_herm (X j)).eq

theorem powers_unit (X : SeqMat A) (τ : ℕ → ℝ) : UnitarySeq (powers X τ) :=
  waves_unit (log_self X) τ

theorem powers_adj (X : SeqMat A) (τ : ℕ → ℝ) : seqAdj (powers X τ) = powers X (-τ) :=
  waves_adj (log_self X) τ

theorem waves_near (hl : seqAdj L = L) (ht : ∀ j, |τ j| ≤ b) (he : s.Near (L*M) (M*L)) :
    s.Near (waves L τ * M) (M * waves L τ) := by
  apply ((DecayScale.Moderate.const s b).mul_fast he).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (HS_nonneg _)]
  exact (flow_gap (L := L j) (congrFun hl j) (τ j) (M j)).trans
    (mul_le_mul_of_nonneg_right (ht j) (HS_nonneg _))

theorem waves_weighted (hl : seqAdj L = L) (ht : ∀ j, |τ j| ≤ b)
    (hm : s.Poly M) (hh : s.Near (H * L) (L * H)) (hc : s.Near (L*M*H) (M*L*H)) :
    s.Near (waves L τ * M * H) (M * waves L τ * H) := by
  have he : s.Near (L * (M*H)) (M*H*L) := by
    rw [← mul_assoc]
    refine hc.trans ?_
    rw [mul_assoc,mul_assoc]
    exact hh.symm.left hm
  have hb := waves_near hl ht he
  rw [mul_assoc,mul_assoc]
  refine hb.trans ?_
  rw [mul_assoc]
  exact (waves_near hl ht hh.symm).symm.left hm

end StrongAdditivity.Frequency
