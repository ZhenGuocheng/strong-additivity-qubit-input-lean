import StrongAdditivity.QutritIndependence
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! # Entanglement varies in the weighted alternating subspace -/

noncomputable section
namespace StrongAdditivity.Qutrit
open QIT Matrix
open scoped ComplexOrder

theorem binary_phi (p : ℝ) :
    Real.binEntropy p = -(phi p + phi (1 - p)) := by
  rw [Real.binEntropy,Real.log_inv,Real.log_inv,phi,phi]
  ring

theorem filtered_entropy (i : Tri) : ent (columnKet second i) = -∑ j, phi (leftSecond i j) := by
  rw [ent,← neg_neg (entropy _),← g_state,second_left,realDiag,g_diagonal]

theorem ent_12 : ent (columnKet second 0) = Real.binEntropy (1/5) := by
  rw [filtered_entropy,binary_phi]
  norm_num [Tri,Fin.sum_univ_succ,leftSecond]

theorem ent_13 : ent (columnKet second 1) = Real.binEntropy (1/10) := by
  rw [filtered_entropy,binary_phi]
  norm_num [Tri,Fin.sum_univ_succ,leftSecond]

theorem filtered_strict : ent (columnKet second 1) < ent (columnKet second 0) := by
  rw [ent_12,ent_13]
  exact Real.binEntropy_strictMonoOn (by norm_num [Set.mem_Icc])
    (by norm_num [Set.mem_Icc]) (by norm_num)

theorem variable_entanglement :
    ∃ x y : PureVector (Tri × Tri), x.amp ∈ supp (frameState second) ∧
      y.amp ∈ supp (frameState second) ∧ ent x < ent y :=
  ⟨_,_,column_in_space second 1,column_in_space second 0,filtered_strict⟩

end StrongAdditivity.Qutrit
