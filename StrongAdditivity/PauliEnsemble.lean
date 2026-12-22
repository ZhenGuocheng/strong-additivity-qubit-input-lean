import StrongAdditivity.PauliEigenvectors

/-! # A six-state product ensemble of the normalized symmetric projector -/

noncomputable section
namespace StrongAdditivity.RankThree
open QIT Matrix
open scoped ComplexOrder

open scoped Kronecker

def pauliEnsemble := (equalLaw (Tri × Q)).mix fun p => (pauliKet p).state.prod (pauliKet p).state

def pauliSum : CMatrix (Q × Q) :=
  (1/4 : ℂ) • ((1 : CMatrix Q) ⊗ₖ (1 : CMatrix Q)) +
    (1/12 : ℂ) • ∑ i : Tri, sigma i ⊗ₖ sigma i

theorem ensemble_entry (d f e g : Q) :
    pauliEnsemble.matrix (d,f) (e,g) =
      ∑ i : Tri, ∑ a : Q, (1/6 : ℂ) * ((pauliKet (i,a)).state.matrix d e *
        (pauliKet (i,a)).state.matrix f g) := by
  rw [pauliEnsemble,Law.mix_matrix,Matrix.sum_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.smul_apply,Complex.real_smul,equalLaw_apply]
  norm_num [Tri,Q]
  rfl

theorem pauli_expansion : pauliEnsemble.matrix = pauliSum := by
  ext ⟨d,f⟩ ⟨e,g⟩
  rw [ensemble_entry,pauliSum,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
    Matrix.sum_apply]
  simp only [Q,Tri,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,pauli_matrix,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  simp
  ring

set_option maxHeartbeats 1800000 in
theorem pauli_projector : pauliSum = (frameState W).matrix := by
  rw [frame_matrix]
  ext ⟨d,f⟩ ⟨e,g⟩
  rw [pauliSum,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.sum_apply,
    Matrix.smul_apply,Matrix.mul_apply]
  fin_cases d <;> fin_cases f <;> fin_cases e <;> fin_cases g <;>
    norm_num [sigma,Tri,Fin.sum_univ_succ,Matrix.one_apply,W_entry,rightBasis] <;>
    ring_nf <;> norm_num [invRoot_sq,Complex.I_sq]

theorem product_decomposition : pauliEnsemble = ζ.state.marginalB := by
  rw [marginal_DF]
  exact State.ext (pauli_expansion.trans pauli_projector)

theorem formation_DF : EF ζ.state.marginalB = 0 := by
  rw [← product_decomposition]
  exact EF_separable (equalLaw (Tri × Q)) pauliKet pauliKet

end StrongAdditivity.RankThree
