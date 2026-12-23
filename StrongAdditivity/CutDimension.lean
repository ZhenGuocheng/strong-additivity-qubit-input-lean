import StrongAdditivity.SpectralCut
import StrongAdditivity.Branches

/-! # Dimension and test vectors of spectral subspaces -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]
  {X Y P Q T V W : CMatrix A} {a b s r δ μ : ℝ}

theorem frame_rank_le (U : BasisU A) (X : CMatrix A) :
    (inFrame U X).rank ≤ X.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem cut_rank (U : BasisU A) (s : Finset A) : (cut U s).rank = s.card := by
  let d : A → ℝ := fun i => if i ∈ s then 1 else 0
  have he : (realDiag d).rank = s.card := by
    rw [realDiag, Matrix.rank_diagonal]
    simp [d]
  apply le_antisymm
  · unfold cut outFrame
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_right _ _).trans_eq he)
  · rw [← he, show realDiag d = inFrame U (cut U s) from (frame_cut _ _).symm]
    exact frame_rank_le _ _

theorem cut_fixes (U : BasisU A) (s : Finset A) {v : A → ℂ}
    (hv : v ∈ (cut U s).mulVecLin.range) : cut U s * rankOneMatrix v = rankOneMatrix v := by
  have he : cut U s *ᵥ v = v := by
    obtain ⟨u,rfl⟩ := hv
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,cut_idem]
  rw [rankOneMatrix,mul_vecMulVec,he]

theorem compress_pair (U : BasisU A) (s : Finset A) {v : A → ℂ}
    (hv : v ∈ (cut U s).mulVecLin.range) (M : CMatrix A) :
    trPair (rankOneMatrix v) (cut U s * M * cut U s) = trPair (rankOneMatrix v) M := by
  have he := cut_fixes U s hv
  have hr := congrArg Matrix.conjTranspose he
  rw [Matrix.conjTranspose_mul,cut_adjoint,rankOneMatrix_conjTranspose] at hr
  rw [trPair,← Matrix.mul_assoc,← Matrix.mul_assoc,hr,Matrix.trace_mul_comm _ (cut U s),
    ← Matrix.mul_assoc,he,trPair]

theorem mass_pair_cut (U : BasisU A) (s : Finset A) {v : A → ℂ}
    (hv : v ∈ (cut U s).mulVecLin.range) :
    trPair (rankOneMatrix v) (cut U s) = mass v := by
  rw [trPair,Matrix.trace_mul_comm,cut_fixes U s hv,mass]

end StrongAdditivity.IntegralProbe
