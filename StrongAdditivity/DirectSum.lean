import StrongAdditivity.Objective

/-! # Homogeneity and direct sums of the trace functional -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped ComplexOrder MatrixOrder

variable {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype I] [DecidableEq I]

theorem g_spectral {M : CMatrix A} (hM : M.IsHermitian) :
    g M = ∑ i, phi (hM.eigenvalues i) := by
  have h : M = (hM.eigenvectorUnitary : CMatrix A) *
      Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) *
      star (hM.eigenvectorUnitary : CMatrix A) := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hM.spectral_theorem
  conv_lhs => rw [h]
  exact g_of_spectrum _ _

theorem g_multiset {M : CMatrix A} (hM : M.IsHermitian) :
    g M = ((eigenvalueMultiset hM).map phi).sum := by
  rw [g_spectral hM, eigenvalueMultiset, Finset.sum_eq_multiset_sum, Multiset.map_map]
  rfl

theorem g_blockDiagonal (M : I → CMatrix A) (h : ∀ i, (M i).IsHermitian) :
    g (Matrix.blockDiagonal M) = ∑ i, g (M i) := by
  rw [g_multiset (blockDiagonal_isHermitian M h), eigenvalueMultiset_blockDiagonal,
    Multiset.map_bind, multiset_sum_bind]
  simp_rw [fun i => g_multiset (h i)]
  rw [Finset.sum_eq_multiset_sum]

omit [DecidableEq B] in
theorem G_blockDiagonal (X : I → Matrix A B ℂ) :
    G (Matrix.blockDiagonal X) = ∑ i, G (X i) := by
  rw [G, Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
  exact g_blockDiagonal _ fun i => (Matrix.posSemidef_self_mul_conjTranspose (X i)).isHermitian

theorem g_smul {M : CMatrix A} (hM : M.IsHermitian) (c : ℝ) :
    g ((c : ℂ) • M) = phi c * M.trace.re + c * g M := by
  have ht : M.trace.re = ∑ i, hM.eigenvalues i := by
    rw [hM.trace_eq_sum_eigenvalues, Complex.re_sum]
    rfl
  rw [g_multiset (smul_isHermitian_ofReal c M hM), eigenvalueMultiset_smul_ofReal c M hM,
    g_spectral hM, ht]
  have he : ((Multiset.map (fun (x : ℝ) => c * x) (eigenvalueMultiset hM)).map phi).sum =
      ∑ i, phi (c * hM.eigenvalues i) := by
    simp only [eigenvalueMultiset, Multiset.map_map, Finset.sum_eq_multiset_sum, Function.comp_def]
  rw [he]
  simp_rw [phi_mul]
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

omit [DecidableEq B] in
theorem G_smul (X : Matrix A B ℂ) (c : ℂ) :
    G (c • X) = phi (Complex.normSq c) * (hsInner X X).re + Complex.normSq c * G X := by
  unfold G
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show c * star c = (Complex.normSq c : ℂ) from (Complex.mul_conj c),
    g_smul (Matrix.posSemidef_self_mul_conjTranspose X).isHermitian,
    Matrix.trace_mul_comm]
  rfl

theorem G_diagonal (z : A → ℂ) :
    G (Matrix.diagonal z) = ∑ i, phi (Complex.normSq (z i)) := by
  rw [G, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have he (i : A) : z i * star (z i) = (Complex.normSq (z i) : ℂ) := Complex.mul_conj _
  change g (diagonal fun i => z i * star (z i)) = _
  simp_rw [he]
  exact g_diagonal (fun i => Complex.normSq (z i))

end StrongAdditivity
