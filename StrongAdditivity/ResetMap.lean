import StrongAdditivity.ResetGram
import QIT.Channels.Stinespring

/-! # The rank-one reset formula on every input matrix -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Reset
open scoped MatrixOrder ComplexOrder

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {b : PureVector B} {e : PureVector E}
    {V : Matrix (B × E) A ℂ} {L : Matrix B A ℂ} {U : Matrix E A ℂ}

/-- A channel that replaces the missing trace by a fixed pure output. -/
def formula (L : Matrix B A ℂ) (b : PureVector B) (X : CMatrix A) : CMatrix B :=
  L * X * Lᴴ + ((1 - Lᴴ * L) * X).trace • rankOneMatrix b.amp

variable {W : ReferenceIsometry A (B × E)}

theorem Split.single (h : Split W.matrix b e L U) (i k : B) (x y : A) :
    W.outputChannel.map (Matrix.single x y 1) i k =
      L i x * star (L k y) + (1 - Lᴴ * L : CMatrix A) y x * rankOneMatrix b.amp i k := by
  have he : 1 - Lᴴ * L = Uᴴ * U := by simpa only [W.isometry] using h.remainder
  rw [he,← h.pair,ReferenceIsometry.outputChannel_map]
  simp [partialTraceB,Matrix.mul_apply,Matrix.single_apply,ite_mul,mul_ite,ite_and]

theorem Split.output (h : Split W.matrix b e L U) (X : CMatrix A) :
    W.outputChannel.map X = formula L b X := by
  rw [MatrixMap.map_eq_sum_single,formula,Matrix.trace_mul_comm,Matrix.mul_assoc L X]
  ext i k
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,h.single,Matrix.add_apply]
  generalize (1 - Lᴴ * L : CMatrix A) = G
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact Finset.sum_congr rfl fun y _ => by ring

theorem InCross.channel (h : InCross W.matrix b e) :
    let T := extract W.matrix e
    Tᴴ * T ≤ 1 ∧ ∀ X, W.outputChannel.map X = formula T b X := by
  obtain ⟨U,hu⟩ := h.split
  exact ⟨hu.contraction W.isometry,hu.output⟩

end Reset

end StrongAdditivity
