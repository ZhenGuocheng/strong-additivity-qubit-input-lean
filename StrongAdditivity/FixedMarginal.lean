import StrongAdditivity.FixedStatistics
import StrongAdditivity.Scalar

/-! # Pure decompositions preserving a measurement on a local register -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

def labelMasses (I A : Type) [Fintype A] : CMatrix (I × A) →ₗ[ℝ] (I → ℝ) where
  toFun H i := ∑ a, (H (i,a) (i,a)).re
  map_add' X Y := by ext i; simp [Finset.sum_add_distrib]
  map_smul' c X := by ext i; simp [Finset.mul_sum]

omit [DecidableEq I] [DecidableEq A] in
theorem labelMasses_trace : DetectsTrace (labelMasses I A) := by
  intro H hh hz
  rw [Matrix.trace, Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  have he (a : A) : H (i,a) (i,a) = ((H (i,a) (i,a)).re : ℂ) :=
    (Complex.conj_eq_iff_re.mp (hh.apply (i,a) (i,a))).symm
  calc
    _ = ∑ a, ((H (i,a) (i,a)).re : ℂ) := Finset.sum_congr rfl fun a _ => he a
    _ = _ := by
      rw [← Complex.ofReal_sum]
      exact (congrArg Complex.ofReal (congrFun hz i)).trans Complex.ofReal_zero

theorem labelMasses_diag (ρ : State (I × A)) :
    labelMasses I A ρ.matrix = (diagProb ρ.marginalA).weight := by
  funext i
  change (∑ a, (ρ.matrix (i,a) (i,a)).re) = (ρ.marginalA.matrix i i).re
  rw [State.marginalA_matrix, partialTraceB, Complex.re_sum]

theorem fixed_marginal (ρ : State (I × A)) (h : Fintype.card I ≤ 3) :
    ∃ (J : Type) (_ : Fintype J) (w : Law J) (x : J → PureVector (I × A)),
      (∀ j, 0 < w j) ∧ w.mix (fun j => (x j).state) = ρ ∧
      ∀ j, outcome (x j) = diagProb ρ.marginalA := by
  obtain ⟨J,hJ,w,x,hw,he,hx⟩ := fixed_statistics labelMasses_trace h ρ
  refine ⟨J,hJ,w,x,hw,he,fun j => ?_⟩
  specialize hx j
  rw [labelMasses_diag, labelMasses_diag, diag_eq_outcome] at hx
  exact Subtype.ext hx

end StrongAdditivity
