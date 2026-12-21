import StrongAdditivity.Diagonal
import QIT.States.Geometry.FuchsVdG

/-!
# Projection onto simultaneous diagonal entries

The normalized trace distance after truncation is at most the square root of
the discarded Hilbert–Schmidt mass. This estimate is independent of block size.
-/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def diagPart (y : PureVector (I × (J × J))) (p : I × (J × J)) : ℂ :=
  if p.2.1 = p.2.2 then y.amp p else 0

def offMass (y : PureVector (I × (J × J))) := mass (y.amp - diagPart y)

theorem mass_split (y : PureVector (I × (J × J))) :
    offMass y + mass (diagPart y) = 1 := by
  rw [← mass_ket y, offMass, mass_normSq, mass_normSq, mass_normSq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.2.1 = p.2.2 <;> simp [diagPart, hp]

theorem diagPart_inner (y : PureVector (I × (J × J))) :
    star y.amp ⬝ᵥ diagPart y = (mass (diagPart y) : ℂ) := by
  rw [← trace_ket_real, rankOneMatrix_trace, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.2.1 = p.2.2 <;> simp [diagPart, hp, mul_comm]

def truncateTuple (y : PureVector (I × (J × J))) (h : offMass y < 1) :
    PureVector (I × (J × J)) :=
  PureVector.normalize (diagPart y) (show 0 < mass (diagPart y) by linarith [mass_split y])

theorem truncate_diagonal (y : PureVector (I × (J × J))) (h : offMass y < 1) :
    ∃ z : J → I → ℂ, blocks (truncateTuple y h) = diagonalTuple z := by
  refine ⟨fun j i => (truncateTuple y h).amp (i,j,j), ?_⟩
  funext i
  ext j k
  by_cases he : j = k
  · subst k
    simp [diagonalTuple, blocks, coeff, slice]
  · rw [diagonalTuple, Matrix.diagonal_apply_ne _ he]
    change (Real.sqrt (mass (diagPart y)))⁻¹ • diagPart y (i,j,k) = 0
    simp [diagPart, he]

theorem truncate_overlap (y : PureVector (I × (J × J))) (h : offMass y < 1) :
    y.overlapSq (truncateTuple y h) = mass (diagPart y) := by
  let p := mass (diagPart y)
  have hp : 0 < p := by unfold p; linarith [mass_split y]
  have he : y.overlap (truncateTuple y h) = (Real.sqrt p : ℂ) := by
    change star y.amp ⬝ᵥ (((Real.sqrt p)⁻¹ : ℝ) : ℂ) • diagPart y = _
    rw [dotProduct_smul, diagPart_inner, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_inj]
    change (Real.sqrt p)⁻¹ * p = Real.sqrt p
    rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr hp).ne', ← sq, Real.sq_sqrt hp.le]
  rw [PureVector.overlapSq, he, Complex.normSq_ofReal, ← sq, Real.sq_sqrt hp.le]

theorem truncate_distance (y : PureVector (I × (J × J))) (h : offMass y < 1) :
    y.state.normalizedTraceDistance (truncateTuple y h).state ≤ Real.sqrt (offMass y) := by
  have hl := y.normalizedTraceDistance_le_sqrt_one_sub_overlapSq (truncateTuple y h)
  rwa [truncate_overlap, show 1 - mass (diagPart y) = offMass y by linarith [mass_split y]] at hl

end StrongAdditivity
