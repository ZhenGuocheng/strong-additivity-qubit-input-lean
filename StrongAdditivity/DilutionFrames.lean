import StrongAdditivity.CyclicFrames
import StrongAdditivity.FrameSizes

/-! # Isometric placement of Schmidt vectors and the averaged marginal -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- A coefficient matrix with the prescribed first marginal determines
a normalized bipartite pure state. -/
theorem vector_of_gram (z : PureVector (A × B)) (M : Matrix A C ℂ)
    (h : M * Mᴴ = z.state.marginalA.matrix) :
    ∃ y : PureVector (A × C), coeff y.amp = M ∧ y.state.marginalA = z.state.marginalA := by
  let u : A × C → ℂ := fun p => M p.1 p.2
  have he : partialTraceB (rankOneMatrix u) = M * Mᴴ := by
    ext a b
    simp [u,partialTraceB,Matrix.mul_apply]
  have ht : (rankOneMatrix u).trace = 1 := by
    rw [← partialTraceB_trace,he,h,State.trace_eq_one]
  let y : PureVector (A × C) := ⟨u,ht⟩
  refine ⟨y,rfl,State.ext ?_⟩
  rw [pure_left]
  exact h

/-- Changing the right frame leaves the left marginal invariant. -/
theorem change_frame (z : PureVector (A × B)) (s : SVDBasis (coeff z.amp))
    (V : ReferenceIsometry s.A C) :
    ∃ y : PureVector (A × C), y.state.marginalA = z.state.marginalA ∧
      y.state.marginalB.matrix = (V.matrix * realDiag s.vals * V.matrixᴴ)ᵀ := by
  let M := s.L.matrix * realDiag s.d * V.matrixᴴ
  let t : SVDBasis M := ⟨s.A,s.L,V,s.d,s.pos,rfl⟩
  have he : M * Mᴴ = z.state.marginalA.matrix := by
    rw [pure_left,s.left_gram,t.left_gram]
    rfl
  obtain ⟨y,hy,hl⟩ := vector_of_gram z M he
  refine ⟨y,hl,?_⟩
  rw [pure_right,hy]
  change Mᵀ * (Mᴴ)ᵀ = _
  rw [← Matrix.transpose_mul,t.right_gram]
  rfl

theorem spread (z : PureVector (A × B)) {d : ℕ} [NeZero d] (h : schmidtRank z.amp ≤ d) :
    ∃ y : Fin d → PureVector (A × Fin d),
      (∀ k, (y k).state.marginalA = z.state.marginalA) ∧
      (equalLaw (Fin d)).mix (fun k => (y k).state.marginalB) =
        State.maximallyMixed (Fin d) := by
  obtain ⟨s⟩ := svd_exists (coeff z.amp)
  have hc : Fintype.card s.A ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin,CoefficientFrame.compact_dimension]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  choose y hy hm using fun k => change_frame z s (shift e k)
  refine ⟨y,hy,State.ext ?_⟩
  rw [Law.mix_matrix]
  simp_rw [hm]
  apply shift_average
  rw [← s.trace_vals,hsSq,← pure_left,State.trace_eq_one,Complex.one_re]

end Preparation

end StrongAdditivity
