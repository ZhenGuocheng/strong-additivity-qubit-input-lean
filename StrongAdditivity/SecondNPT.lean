import StrongAdditivity.FirstNPT

/-! # Negative principal submatrices for the weighted alternating frame -/

noncomputable section
namespace StrongAdditivity.Qutrit
open QIT Matrix
open scoped ComplexOrder

def secondIndices : Fin 2 → Tri × Tri := ![(0,2),(1,1)]

def offPair (c : ℂ) : CMatrix (Fin 2) := !![0,c; c,0]

theorem pair_eigenvector (c : ℂ) :
    offPair c *ᵥ ![1,-1] = (-c) • (![1,-1] : Fin 2 → ℂ) := by
  ext i
  fin_cases i <;> simp [offPair,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem pair_negative (c : ℂ) (hc : 0 < c.re) : ¬ (offPair c).PosSemidef := by
  intro h
  have ht := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg ![1,-1])).1
  rw [pair_eigenvector] at ht
  simp [dotProduct,Fin.sum_univ_two] at ht
  linarith

theorem invRoot_fifty : invRoot 50 = invRoot 5 * invRoot 10 := by
  rw [invRoot,invRoot,invRoot,show ((50:ℕ) : ℝ) = (5:ℕ) * ((10:ℕ) : ℝ) by norm_num,
    Real.sqrt_mul (by positivity),Complex.ofReal_mul,mul_inv]

theorem second_minor :
    (pptMatrix second.outputChannel).submatrix secondIndices secondIndices =
      offPair (6 * invRoot 50) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [secondIndices,offPair,ppt_entry,second_columns,secondBasis,
      Matrix.mul_apply,Tri,Fin.sum_univ_succ,invRoot_fifty,map_ofNat] <;> ring

theorem second_complement_minor :
    (pptMatrix (complement second).outputChannel).submatrix secondIndices secondIndices =
      offPair (invRoot 50) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [secondIndices,offPair,ppt_entry,complement_columns,second_columns,secondBasis,
      Matrix.mul_apply,Tri,Fin.sum_univ_succ,invRoot_fifty]
  ring

theorem second_npt :
    ¬ (pptMatrix second.outputChannel).PosSemidef ∧
    ¬ (pptMatrix (complement second).outputChannel).PosSemidef := by
  have h1 : 0 < (invRoot 50).re := by
    rw [invRoot,← Complex.ofReal_inv,Complex.ofReal_re]
    positivity
  have h2 : 0 < (6 * invRoot 50).re := by
    norm_num [Complex.mul_re]
    positivity
  constructor
  · intro h
    have hs := h.submatrix secondIndices
    rw [second_minor] at hs
    exact pair_negative _ h2 hs
  · intro h
    have hs := h.submatrix secondIndices
    rw [second_complement_minor] at hs
    exact pair_negative _ h1 hs

theorem second_not_breaking :
    ¬ EntanglementBreaking second.outputChannel ∧
    ¬ EntanglementBreaking (complement second).outputChannel :=
  ⟨(not_breaking_of_npt _ second_npt.1).2,(not_breaking_of_npt _ second_npt.2).2⟩

end StrongAdditivity.Qutrit
