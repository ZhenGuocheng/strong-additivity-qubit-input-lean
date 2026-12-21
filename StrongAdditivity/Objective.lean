import StrongAdditivity.Blocks

/-! # Equivalence with the literal matrix inequality in Lemma S1(i) -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Set

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

/-- The functional `J₀` on a tuple of arbitrary rectangular matrices. -/
def J₀ (K : I → Matrix B E ℂ) (C : CMatrix I) (Y : I → Matrix D F ℂ) :=
  G (combine K Y) - ∑ i, G (Y i) - (blockCost C Y).re

/-- The same functional with scalar blocks. -/
def Jscalar (K : I → Matrix B E ℂ) (C : CMatrix I) (x : I → ℂ) :=
  G (scalarCombine K x) - ∑ i, phi (Complex.normSq (x i)) -
    (∑ i, ∑ j, C i j * (star (x i) * x j)).re

theorem J₀_eq (V : ReferenceIsometry I (B × E)) (C : CMatrix I)
    (y : PureVector (I × (D × F))) :
    J₀ (columns V) C (blocks y) = blockObjective V C y := by
  rw [J₀, G_combine, blockCost_trace, blockObjective, charge, retained, shannon]
  simp only [blocks, G_branch, Finset.sum_sub_distrib, phi, ent]
  ring

theorem diag_ket (x : PureVector I) (i : I) :
    diagProb x.state i = Complex.normSq (x.amp i) := by
  change (x.state.matrix i i).re = _
  simp [Complex.normSq_apply, Complex.mul_re]

theorem Jscalar_eq (V : ReferenceIsometry I (B × E)) (C : CMatrix I) (x : PureVector I) :
    Jscalar (columns V) C x.amp = scalarObjective V C x := by
  have hc : (∑ i, ∑ j, C i j * (star (x.amp i) * x.amp j)) =
      (C * x.state.matrix).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, PureVector.state_matrix_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm (star _)]
  rw [Jscalar, G_scalarCombine, hc, scalarObjective, charge, shannon]
  simp only [diag_ket, phi, sub_eq_add_neg]

omit [DecidableEq I] in
theorem charge_continuous (C : CMatrix I) : Continuous (charge C) := by
  unfold charge
  exact Complex.continuous_re.comp (Continuous.matrix_trace (continuous_const.mul continuous_id))

theorem scalarObjective_continuous (V : ReferenceIsometry I (B × E)) (C : CMatrix I) :
    Continuous (scalarObjective V C) := by
  unfold scalarObjective shannon
  exact ((signal_continuous V.outputChannel).neg.add
    (continuous_finsetSum _ fun i _ =>
      Real.continuous_mul_log.comp (diag_prob_continuous i)).neg).sub
    ((charge_continuous C).comp (State.continuous_matrix.comp PureVector.state_continuous))

theorem scalar_maximum [Nonempty I] (V : ReferenceIsometry I (B × E)) (C : CMatrix I) :
    ∃ x : PureVector I, ∀ z : PureVector I,
      Jscalar (columns V) C z.amp ≤ Jscalar (columns V) C x.amp := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set (PureVector I)).Nonempty from
      ⟨basisKet (Classical.arbitrary I), mem_univ _⟩)
    (scalarObjective_continuous V C).continuousOn
  refine ⟨x, fun z => ?_⟩
  rw [Jscalar_eq, Jscalar_eq]
  exact hx (mem_univ z)

/-- A fixed normalized tuple satisfies the entropy comparison exactly when
its matrix functional is at most the largest scalar functional. -/
theorem scalarDominance_iff (V : ReferenceIsometry I (B × E)) (y : PureVector (I × (D × F))) :
    ScalarDominance V y ↔ ∀ C : CMatrix I, C.IsHermitian → ∃ x : PureVector I,
      J₀ (columns V) C (blocks y) ≤ Jscalar (columns V) C x.amp := by
  simp only [ScalarDominance, J₀_eq, Jscalar_eq]

/-- Lemma S1(i) with the maximum attained by a common scalar tuple for all
block sizes. Only the coefficients and the Hermitian cost determine it. -/
def MatrixTwoBlock : Prop :=
  ∀ {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (K : Fin 2 → Matrix B E ℂ),
    (∀ i j, hsInner (K i) (K j) = (1 : CMatrix (Fin 2)) i j) →
    ∀ C : CMatrix (Fin 2), C.IsHermitian → ∃ x : PureVector (Fin 2),
      (∀ z : PureVector (Fin 2), Jscalar K C z.amp ≤ Jscalar K C x.amp) ∧
      ∀ {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
        (Y : Fin 2 → Matrix D F ℂ), tupleMass Y = 1 → J₀ K C Y ≤ Jscalar K C x.amp

theorem twoBlock_iff_matrix : TwoBlockEstimate ↔ MatrixTwoBlock := by
  constructor
  · intro h B E _ _ _ _ K hK C hc
    let V := isometryOfFrame K hK
    obtain ⟨x, hx⟩ := scalar_maximum V C
    refine ⟨x, hx, ?_⟩
    intro D F _ _ _ _ Y hy
    obtain ⟨z, hz⟩ := (scalarDominance_iff V _).mp (h V (pack Y hy)) C hc
    exact hz.trans (hx z)
  · intro h B E D F _ _ _ _ _ _ _ _ V y
    apply (scalarDominance_iff V y).mpr
    intro C hc
    obtain ⟨x, _, hx⟩ := h (columns V) (columns_orthonormal V) C hc
    exact ⟨x, hx (blocks y) (blocks_unit y)⟩

end StrongAdditivity
