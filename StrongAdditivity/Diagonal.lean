import StrongAdditivity.ScalarScaling

/-! # Scalar reduction for diagonal tuples in any dimension -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {I B E J : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]

def diagonalTuple (z : J → I → ℂ) (i : I) : CMatrix J :=
  Matrix.diagonal fun j => z j i

omit [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype J] in
theorem combine_diagonal (K : I → Matrix B E ℂ) (z : J → I → ℂ) :
    combine K (diagonalTuple z) = Matrix.blockDiagonal (fun j => scalarCombine K (z j)) := by
  ext ⟨b, j⟩ ⟨e, k⟩
  by_cases h : j = k
  · subst k
    simp [combine, Matrix.sum_apply, diagonalTuple, scalarCombine, mul_comm]
  · simp [combine, Matrix.sum_apply, diagonalTuple,
      Matrix.blockDiagonal_apply, h]

theorem hsInner_diagonal (v w : J → ℂ) :
    hsInner (Matrix.diagonal v) (Matrix.diagonal w) = ∑ j, star (v j) * w j := by
  rw [hsInner, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  rfl

omit [DecidableEq I] in
theorem tupleMass_diagonal (z : J → I → ℂ) :
    tupleMass (diagonalTuple z) = ∑ j, mass (z j) := by
  simp only [tupleMass, diagonalTuple, hsInner_diagonal, Complex.re_sum, mass_normSq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  exact congrArg Complex.re (Complex.mul_conj _)

omit [DecidableEq I] in
theorem blockCost_diagonal (C : CMatrix I) (z : J → I → ℂ) :
    blockCost C (diagonalTuple z) = ∑ j, ∑ i, ∑ k, C i k * (star (z j i) * z j k) := by
  simp only [blockCost, diagonalTuple, hsInner_diagonal, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq I] [DecidableEq E] in
theorem J₀_diagonal (K : I → Matrix B E ℂ) (C : CMatrix I) (z : J → I → ℂ) :
    J₀ K C (diagonalTuple z) = ∑ j, Jscalar K C (z j) := by
  rw [J₀, combine_diagonal, G_blockDiagonal, blockCost_diagonal]
  simp only [diagonalTuple, G_diagonal, Complex.re_sum, Jscalar, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => phi (Complex.normSq (z j i)))]

/-- The logarithms of the masses cancel at every diagonal position, even
when the entire column of scalar entries is zero. -/
theorem diagonal_average [Nonempty I] (V : ReferenceIsometry I (B × E))
    (C : CMatrix I) (z : J → I → ℂ) :
    J₀ (columns V) C (diagonalTuple z) =
      ∑ j, mass (z j) * scalarObjective V C (normalized (z j)) := by
  simp_rw [J₀_diagonal, Jscalar_normalized]

theorem diagonal_dominance [Nonempty I] (V : ReferenceIsometry I (B × E))
    (C : CMatrix I) (z : J → I → ℂ) (hz : tupleMass (diagonalTuple z) = 1) :
    ∃ x : PureVector I, J₀ (columns V) C (diagonalTuple z) ≤ scalarObjective V C x := by
  obtain ⟨x, hx⟩ := scalar_maximum V C
  simp_rw [Jscalar_eq] at hx
  rw [tupleMass_diagonal] at hz
  rw [diagonal_average]
  let p : Law J := ⟨fun j => mass (z j), fun j => mass_nonneg _, hz⟩
  exact ⟨x, (p.mean_mono (g := fun _ => scalarObjective V C x)
    (f := fun j => scalarObjective V C (normalized (z j))) (fun _ _ => hx _)).trans_eq
      (p.mean_const _)⟩

theorem scalarDominance_diagonal (V : ReferenceIsometry I (B × E))
    (y : PureVector (I × (J × J))) (z : J → I → ℂ)
    (h : blocks y = diagonalTuple z) : ScalarDominance V y := by
  let : Nonempty I := y.state.marginalA.nonempty
  intro C _
  rw [← J₀_eq, h]
  exact diagonal_dominance V C z (h ▸ blocks_unit y)

end StrongAdditivity
