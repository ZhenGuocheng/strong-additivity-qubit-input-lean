import StrongAdditivity.ThreeFrames
import StrongAdditivity.ProjectionMass
import StrongAdditivity.FilteredEntropy
import StrongAdditivity.SpreadOrder

/-! # Attainment and the exact positive entropy gap -/

noncomputable section
namespace StrongAdditivity.RankThree
open QIT Matrix
open scoped ComplexOrder

theorem endpoint_state : (columnKet V 0).state.marginalA.matrix = realDiag ![3/4,1/4] := by
  rw [pure_left,Qutrit.column_matrix]
  change leftBasis 0 * (leftBasis 0)ᴴ = _
  ext a b
  rw [Matrix.mul_apply]
  fin_cases a <;> fin_cases b <;>
    norm_num [leftBasis,realDiag,Matrix.diagonal_apply,E,Fin.sum_univ_succ,star_mul',map_ofNat]
  ring_nf
  norm_num [invRoot_sq]

theorem endpoint_entropy : ent (columnKet V 0) = Real.binEntropy (1/4) := by
  rw [ent,← neg_neg (entropy _),← g_state,endpoint_state,realDiag,g_diagonal,Qutrit.binary_phi]
  norm_num [Q,Fin.sum_univ_succ]
  ring

theorem endpoint_in_support : (columnKet V 0).amp ∈ supp ζ.state.marginalA := by
  rw [marginal_BE]
  exact Qutrit.column_in_space V 0

theorem endpoint_mate :
    (columnKet W 0).amp = (basisKet (0,0) : PureVector (Q × Q)).amp ∧
    schmidtMate V W (columnKet W 0).amp = (columnKet V 0).amp := by
  constructor
  · funext ⟨d,f⟩
    rw [column_amp,W_entry]
    fin_cases d <;> fin_cases f <;> norm_num [rightBasis,basisKet,Pi.single_apply]
  · change schmidtMate V W (W.matrix *ᵥ (basisKet 0).amp) = V.matrix *ᵥ (basisKet 0).amp
    rw [schmidtMate_coord]
    have hs : star (basisKet (0 : Tri)).amp = (basisKet (0 : Tri)).amp := by
      funext i
      simp [basisKet,Pi.single_apply]
    rw [hs]

theorem contraction_attained :
    mass ((coeff (columnKet V 0).amp)ᴴ *ᵥ (basisKet (0 : Q)).amp) = 3/4 := by
  rw [mass_adjoint,← pure_left,endpoint_state]
  change (star (Pi.single 0 (1:ℂ) : Q → ℂ) ⬝ᵥ (realDiag ![3/4,1/4] *ᵥ Pi.single 0 1)).re = _
  norm_num [Matrix.mulVec_single_one,Pi.single_apply,dotProduct,Q,Fin.sum_univ_succ,realDiag,Matrix.col]

theorem entropy_gap : Real.binEntropy (1/4) + Real.log 2 - Real.log 3 =
    1/4 * Real.log (4096/2187) := by
  rw [Qutrit.binary_phi,show (1:ℝ)-1/4 = 3/4 by norm_num,phi,phi,
    Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num),Real.log_one,
    show (4096:ℝ) = 2^12 by norm_num,show (2187:ℝ) = 3^7 by norm_num,
    show (4:ℝ) = 2^2 by norm_num,Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast
  ring

theorem entropy_gap_pos : Real.log 3 < Real.binEntropy (1/4) + Real.log 2 := by
  apply sub_pos.mp
  rw [entropy_gap]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

end StrongAdditivity.RankThree
