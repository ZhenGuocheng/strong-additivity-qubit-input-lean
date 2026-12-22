import StrongAdditivity.SymmetricThree
import StrongAdditivity.SchmidtMate

/-! # The four equally weighted Dicke vectors and the two identical two-qubit marginals -/

noncomputable section
namespace StrongAdditivity.RankThree
open QIT Matrix
open scoped ComplexOrder

theorem ζ_coeff (b : Q) (e : E) (d f : Q) :
    ζ.amp ((b,e),(d,f)) = invRoot 3 * ∑ i : Tri, leftBasis i b e * rightBasis i d f := by
  change coeff (V.applyPureVector (coherent W)).amp (b,e) (d,f) = _
  rw [coherent_coeff,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  rfl

set_option maxHeartbeats 1600000 in
theorem ζ_amp (b : Q) (e : E) (d f : Q) :
    ζ.amp ((b,e),(d,f)) = amp3 e b d f / 2 := by
  rw [ζ_coeff]
  fin_cases b <;> fin_cases e <;> fin_cases d <;> fin_cases f <;>
    norm_num [leftBasis,rightBasis,Tri,Fin.sum_univ_succ,amp3,wt] <;>
    ring_nf <;> norm_num [invRoot_sq]

theorem state_definition : ζ.reindex environmentFirst = coherent U := by
  apply ket_ext
  funext ⟨j,b,d,f⟩
  change ζ.amp ((b,j),(d,f)) = (coherent U).amp (j,b,d,f)
  rw [ζ_amp,coherent_amp,U_entry]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num [E,h4,div_eq_mul_inv]

theorem marginal_BDF : (ζ.state.reindex environmentFirst).marginalB = frameState U := by
  rw [← PureVector.reindex_state,state_definition,coherent_right]

theorem cycle (b d f : Q) (e : E) : ζ.amp ((b,e),(d,f)) = ζ.amp ((f,e),(b,d)) := by
  have he : wt b d f = wt f b d := by unfold wt; omega
  rw [ζ_amp,ζ_amp,amp3,amp3,he]

theorem marginal_BD : (groupPairs ζ.state).marginalA = frameState W := by
  rw [← marginal_DF]
  apply State.ext
  ext ⟨b,d⟩ ⟨b',d'⟩
  simp only [groupPairs,State.marginalA_matrix,State.marginalB_matrix,partialTraceB,partialTraceA,
    State.reindex_matrix,Matrix.submatrix_apply,Fintype.sum_prod_type,PureVector.state_matrix_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro e _
  change ζ.amp ((b,e),(d,f)) * star (ζ.amp ((b',e),(d',f))) =
    ζ.amp ((f,e),(b,d)) * star (ζ.amp ((f,e),(b',d')))
  rw [cycle b d f,cycle b' d' f]

theorem entropy_BD : entropy (groupPairs ζ.state).marginalA = Real.log 3 := by
  rw [marginal_BD,frame_entropy]
  norm_num [Tri]

end StrongAdditivity.RankThree
