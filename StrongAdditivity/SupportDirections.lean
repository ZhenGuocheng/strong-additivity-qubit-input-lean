import StrongAdditivity.Criteria

/-! # Two-sided positive perturbations supported on a density matrix -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]

theorem subframe (ρ : State A) (h : Fintype.card I ≤ ρ.matrix.rank) :
    ∃ V : ReferenceIsometry I A, ∀ i, (fun a => V.matrix a i) ∈ supp ρ := by
  classical
  let H := ρ.pos.isHermitian
  let U := H.eigenvectorUnitary
  obtain ⟨e⟩ : Nonempty (I ↪ {i : A // H.eigenvalues i ≠ 0}) :=
    Function.Embedding.nonempty_of_card_le (h.trans_eq H.rank_eq_card_non_zero_eigs)
  let V := selectColumns U (e.trans (Function.Embedding.subtype _))
  refine ⟨V, fun i => ?_⟩
  have hp : 0 < spectrumLaw ρ (e i).val :=
    lt_of_le_of_ne ((spectrumLaw ρ).nonneg _) (e i).property.symm
  have hm := (spectrumLaw ρ).ket_mem_mix (eigenket ρ) hp
  rw [spectral_mix] at hm
  exact hm

theorem matrix_factor (ρ : State A) (V : ReferenceIsometry I A)
    (hv : ∀ i, (fun a => V.matrix a i) ∈ supp ρ) :
    ∃ (M : CMatrix A) (L : Matrix A I ℂ), ρ.matrix = M * Mᴴ ∧ V.matrix = M * L := by
  let M := CFC.sqrt ρ.matrix
  have he : M * Mᴴ = ρ.matrix := by
    have hh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.matrix)).isHermitian
    rw [hh.eq]
    exact CFC.sqrt_mul_sqrt_self ρ.matrix ρ.pos.nonneg
  have hr : supp ρ ≤ M.mulVecLin.range := by
    rw [supp, ← he, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  choose v h using fun i => show ∃ w, M *ᵥ w = (fun a => V.matrix a i) from hr (hv i)
  refine ⟨M, Matrix.of fun a i => v i a, he.symm, ?_⟩
  ext a i
  exact congrFun (h i).symm a

theorem perturb_one_le (H : CMatrix A) (h : H.IsHermitian) :
    (‖H‖ + 1)⁻¹ • H ≤ (1 : CMatrix A) := by
  have hn : H ≤ ‖H‖ • (1 : CMatrix A) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact IsSelfAdjoint.le_algebraMap_norm_self H (Matrix.isHermitian_iff_isSelfAdjoint.mp h)
  have hh : H ≤ (‖H‖ + 1) • (1 : CMatrix A) := by
    rw [add_smul, one_smul]
    exact hn.trans (le_add_of_nonneg_right zero_le_one)
  have hp : 0 < ‖H‖ + 1 := by positivity
  exact (smul_le_smul_of_nonneg_left hh (inv_pos.mpr hp).le).trans_eq
    (by rw [smul_smul, inv_mul_cancel₀ hp.ne', one_smul])

theorem perturb_one (H : CMatrix A) (h : H.IsHermitian) :
    ∃ t : ℝ, 0 < t ∧ ((1 : CMatrix A) + t • H).PosSemidef ∧
      ((1 : CMatrix A) - t • H).PosSemidef := by
  refine ⟨(‖H‖ + 1)⁻¹, by positivity, ?_, ?_⟩
  · have he := perturb_one_le (-H) h.neg
    rw [norm_neg, smul_neg] at he
    exact Matrix.nonneg_iff_posSemidef.mp (neg_le_iff_add_nonneg.mp he)
  · exact Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr (perturb_one_le H h))

theorem perturb_supported (ρ : State A) (V : ReferenceIsometry I A)
    (hv : ∀ i, (fun a => V.matrix a i) ∈ supp ρ) (H : CMatrix I) (h : H.IsHermitian) :
    ∃ t : ℝ, 0 < t ∧ (ρ.matrix + t • (V.matrix * H * V.matrixᴴ)).PosSemidef ∧
      (ρ.matrix - t • (V.matrix * H * V.matrixᴴ)).PosSemidef := by
  obtain ⟨M, L, hm, hl⟩ := matrix_factor ρ V hv
  have herm : (L * H * Lᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, h.eq, Matrix.mul_assoc]
  obtain ⟨t, ht, hp, hn⟩ := perturb_one _ herm
  refine ⟨t, ht, ?_, ?_⟩
  · rw [hm, hl, Matrix.conjTranspose_mul]
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.mul_assoc] using hp.mul_mul_conjTranspose_same M
  · rw [hm, hl, Matrix.conjTranspose_mul]
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.mul_assoc] using hn.mul_mul_conjTranspose_same M

end StrongAdditivity
