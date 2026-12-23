import StrongAdditivity.RankOneTests
import StrongAdditivity.AddedSpectrum

/-! # Projected mass and preservation of the zero eigenvalues -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]
  {X Y P Q T V W : CMatrix A} {a b s r δ μ : ℝ}

theorem projection_mass (h : X.IsHermitian) (x : PureVector A) :
    mass (kerPart X *ᵥ x.amp) = trPair x.state.matrix (kerPart X) := by
  rw [mass,rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose,
    (ker_herm h).eq,Matrix.mul_assoc,Matrix.trace_mul_comm (kerPart X),
    Matrix.mul_assoc,ker_idem h,trPair,PureVector.state_matrix]

theorem projection_zero (h : X.IsHermitian) (x : PureVector A) :
    trPair x.state.matrix (kerPart X) = 0 ↔ x.state.matrix * kerPart X = 0 := by
  have he : hsSq (x.state.matrix * kerPart X) = trPair x.state.matrix (kerPart X) := by
    rw [hsSq_right,x.state.pos.isHermitian.eq,pure_idempotent,(ker_herm h).eq,ker_idem h]
  rw [← he,sq_vanish]

theorem rank_kept (hx : 0 ≤ X) (x : PureVector A) (hs : 0 < s)
    (hz : trPair x.state.matrix (kerPart X) = 0) :
    (X+s • x.state.matrix).mulVecLin.ker = X.mulVecLin.ker := by
  let h := (nonneg_iff_posSemidef.mp hx).isHermitian
  have hn := (projection_zero h x).mp hz
  rw [ker_update hx x.state.pos.nonneg hs]
  apply inf_eq_left.mpr
  intro v hv
  have hm : X *ᵥ v = 0 := hv
  have hr : X * rankOneMatrix v = 0 := by
    rw [rankOneMatrix,mul_vecMulVec,hm]
    simp
  have ht : x.state.matrix * rankOneMatrix v = 0 := by
    rw [← (ker_fix h).mpr hr,← Matrix.mul_assoc,hn,Matrix.zero_mul]
  change x.state.matrix *ᵥ v = 0
  apply (mass_zero_iff _).mp
  rw [mass,rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose,ht,Matrix.zero_mul,
    trace_zero,Complex.zero_re]

theorem no_added_iff (hx : 0 ≤ X) (h : X.IsHermitian) (x : PureVector A) (hs : 0 < s) :
    added h x s = ∅ ↔ kerPart X *ᵥ x.amp = 0 := by
  rw [← mass_zero_iff,projection_mass h x]
  refine ⟨added_empty hx x hs,?_⟩
  intro hz
  have hn := rank_nullity (X+s • x.state.matrix)
  rw [rank_kept hx x hs hz] at hn
  have hm := rank_nullity X
  have hc : (added h x s).card + X.rank = (X+s • x.state.matrix).rank :=
    added_card hx x hs.le
  rw [← Finset.card_eq_zero]
  omega

end StrongAdditivity.IntegralProbe
