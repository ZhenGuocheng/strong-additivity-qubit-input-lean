import StrongAdditivity.QutritSpaces
import StrongAdditivity.ThinFactor

/-! # The equal Schmidt weights before diagonal scaling -/

noncomputable section
namespace StrongAdditivity.Qutrit
open QIT Matrix
open scoped ComplexOrder

theorem alternating_form (H : CMatrix Tri) (hh : Hᵀ = -H) :
    H = RankSpace.skew (-H 0 1) (H 1 2) (-H 0 2) := by
  have hs (i j : Tri) : H j i = -H i j := congrArg (fun M : CMatrix Tri => M i j) hh
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [RankSpace.skew,hs 0 1,hs 0 2,hs 1 2,skew_zero hh]

set_option maxHeartbeats 1400000 in
theorem alternating_triple (H : CMatrix Tri) (hh : Hᵀ = -H) :
    (2:ℂ) • (H * Hᴴ * H) = (H * Hᴴ).trace • H := by
  rw [alternating_form H hh]
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [RankSpace.skew,Tri,Fin.sum_univ_succ] <;> ring

theorem alternating_square (x : PureVector (Tri × Tri))
    (h : (coeff x.amp)ᵀ = -coeff x.amp) :
    (2:ℂ) • (x.state.marginalA.matrix * x.state.marginalA.matrix) = x.state.marginalA.matrix := by
  have ht := x.state.marginalA.trace_eq_one
  rw [pure_left] at ht ⊢
  rw [← Matrix.mul_assoc,← Matrix.smul_mul,alternating_triple _ h,ht,one_smul]

theorem equal_weights (x : PureVector (Tri × Tri))
    (h : (coeff x.amp)ᵀ = -coeff x.amp) (i : Tri) :
    x.state.marginalA.pos.isHermitian.eigenvalues i = 0 ∨
    x.state.marginalA.pos.isHermitian.eigenvalues i = 1/2 := by
  let hh := x.state.marginalA.pos.isHermitian
  have he := congrArg (inFrame hh.eigenvectorUnitary) (alternating_square x h)
  rw [inFrame_smul,inFrame_mul,hermitian_frame hh,realDiag_mul] at he
  have hr := congrArg (fun M : CMatrix Tri => (M i i).re) he
  norm_num [realDiag] at hr
  have ha : hh.eigenvalues i * (2 * hh.eigenvalues i - 1) = 0 := by
    change 2 * (hh.eigenvalues i * hh.eigenvalues i) = hh.eigenvalues i at hr
    linarith
  rcases mul_eq_zero.mp ha with hz|hz
  · exact Or.inl hz
  · right
    change hh.eigenvalues i = _
    linarith

theorem unfiltered_entropy (x : PureVector (Tri × Tri))
    (h : (coeff x.amp)ᵀ = -coeff x.amp) : ent x = Real.log 2 := by
  let hh := x.state.marginalA.pos.isHermitian
  have ht : ∑ i, hh.eigenvalues i = 1 := by
    have he := congrArg Complex.re hh.trace_eq_sum_eigenvalues
    rw [x.state.marginalA.trace_eq_one,Complex.one_re,Complex.re_sum] at he
    exact he.symm
  have hm (i : Tri) : hh.eigenvalues i * Real.log (hh.eigenvalues i) =
      hh.eigenvalues i * (-Real.log 2) := by
    rcases equal_weights x h i with he|he <;> change hh.eigenvalues i = _ at he <;>
      rw [he] <;> simp
  change entropy x.state.marginalA = _
  rw [entropy_spectral]
  change -(∑ i, hh.eigenvalues i * Real.log (hh.eigenvalues i)) = _
  simp_rw [hm]
  rw [← Finset.sum_mul,ht,one_mul,neg_neg]

end StrongAdditivity.Qutrit
