import StrongAdditivity.Truncation
import StrongAdditivity.Uniform

/-!
# Passage to the scalar maximum

This implements the last limiting argument of the supplement directly on
the original objective. Approximate maximizers may have unbounded size. No
convergence of the matrices themselves is required.
-/

noncomputable section
namespace StrongAdditivity
open QIT

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

/-- A single tuple can be moved close to the diagonal, at arbitrary cost
tolerance and allowing a change of dimension. -/
def DiagonalApprox (V : ReferenceIsometry I (B × E)) (C : CMatrix I)
    (y : PureVector (I × (D × F))) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (w : PureVector (I × (J × J))),
      offMass w ≤ δ ∧ blockObjective V C y ≤ blockObjective V C w + ε

theorem le_scalar_of_approx (V : ReferenceIsometry I (B × E)) {C : CMatrix I}
    (hc : C.IsHermitian) (y : PureVector (I × (D × F))) (h : DiagonalApprox V C y)
    (x : PureVector I) (hx : ∀ z, scalarObjective V C z ≤ scalarObjective V C x) :
    blockObjective V C y ≤ scalarObjective V C x := by
  by_contra! hlt
  let ε := (blockObjective V C y - scalarObjective V C x) / 2
  have hp : 0 < ε := half_pos (sub_pos.mpr hlt)
  obtain ⟨δ, hδ, hu⟩ := uniform_blocks V C hp
  obtain ⟨J, inst, dec, w, hw, hy⟩ := h ε hp (min (1 / 2) (δ ^ 2)) (by positivity)
  have h1 : offMass w < 1 := ((le_min_iff.mp hw).1).trans_lt (by norm_num)
  have he := (truncate_distance w h1).trans
    ((Real.sqrt_le_iff.mpr ⟨hδ.le, (le_min_iff.mp hw).2⟩) : Real.sqrt (offMass w) ≤ δ)
  have ht := (abs_lt.mp (hu w _ he)).2
  obtain ⟨q, hq⟩ := truncate_diagonal w h1
  obtain ⟨z, hz⟩ := scalarDominance_diagonal V _ q hq C hc
  have hh := hz.trans (hx z)
  unfold ε at ht hy
  linarith

theorem dominance_of_approx (V : ReferenceIsometry I (B × E)) (y : PureVector (I × (D × F)))
    (h : ∀ C : CMatrix I, C.IsHermitian → DiagonalApprox V C y) : ScalarDominance V y := by
  let : Nonempty I := y.state.marginalA.nonempty
  intro C hc
  obtain ⟨x, hx⟩ := scalar_maximum V C
  simp_rw [Jscalar_eq] at hx
  exact ⟨x, le_scalar_of_approx V hc y (h C hc) x hx⟩

/-- Removing a uniformly small perturbation of the objective uses the
approximation bound twice. -/
theorem remove_perturbation {x y x' y' ε δ : ℝ} (hx : |x - x'| ≤ δ)
    (hy : |y - y'| ≤ δ) (he : x' ≤ y' + ε) : x ≤ y + ε + 2 * δ := by
  linarith [(abs_le.mp hx).2, (abs_le.mp hy).1]

theorem approx_of_perturbations (V : ReferenceIsometry I (B × E)) (C : CMatrix I)
    (y : PureVector (I × (D × F)))
    (h : ∀ η : ℝ, 0 < η → ∃ J₀' : ℝ, |blockObjective V C y - J₀'| ≤ η ∧
      ∀ δ : ℝ, 0 < δ →
        ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (w : PureVector (I × (J × J))) (J' : ℝ),
          offMass w ≤ δ ∧ |blockObjective V C w - J'| ≤ η ∧ J₀' ≤ J' + η) :
    DiagonalApprox V C y := by
  intro ε he δ hd
  obtain ⟨u, hu, h'⟩ := h (ε / 3) (by positivity)
  obtain ⟨J, inst, dec, w, v, hw, hv, hh⟩ := h' δ hd
  exact ⟨J, inst, dec, w, hw, by linarith [remove_perturbation hu hv hh]⟩

end StrongAdditivity
