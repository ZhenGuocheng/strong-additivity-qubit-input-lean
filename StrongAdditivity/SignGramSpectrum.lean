import StrongAdditivity.SignFactor

/-! # The two exact eigenvalues of the regularized concatenation -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Polynomial

def signBasis : CMatrix Bool := of fun i j => if i && j then -1 else 1

def signValues (l : ℝ) (b : Bool) := if b then 2*l else 2*(1-l)

theorem signBasis_square :
    ((2 : ℂ)⁻¹ • signBasis) * signBasis = 1 ∧
    signBasis * ((2 : ℂ)⁻¹ • signBasis) = 1 := by
  rw [Matrix.smul_mul,Matrix.mul_smul]
  constructor <;> ext i j <;> cases i <;> cases j <;> norm_num [signBasis,Matrix.mul_apply]

theorem sign_diagonal (l : ℝ) :
    signGram l * signBasis = signBasis * realDiag (signValues l) := by
  ext i j
  cases i <;> cases j <;>
    simp [signGram,signBasis,realDiag,signValues,Matrix.mul_apply] <;> ring

theorem sign_eigenvalues {l : ℝ} (hl : l ∈ Set.Icc (0:ℝ) 1) :
    ((signFactor l)ᴴ * signFactor l).charpoly.roots =
      ({((2*l : ℝ) : ℂ), ((2*(1-l) : ℝ) : ℂ)} : Multiset ℂ) := by
  let s := ({((2*l : ℝ) : ℂ), ((2*(1-l) : ℝ) : ℂ)} : Multiset ℂ)
  have he := Matrix.charpoly_mul_comm ((2 : ℂ)⁻¹ • signBasis) (signGram l * signBasis)
  rw [Matrix.mul_assoc (signGram l),signBasis_square.2,Matrix.mul_one,sign_diagonal,
    ← Matrix.mul_assoc,signBasis_square.1,Matrix.one_mul] at he
  have hf : (realDiag (signValues l)).charpoly = (s.map (fun x => X - C x)).prod := by
    rw [realDiag,Matrix.charpoly_diagonal]
    simp [s,signValues,mul_comm]
  rw [sign_factor hl,← he,hf,roots_multiset_prod_X_sub_C]

/-- The smaller of the two eigenvalues controls the column map even when
the concatenation is arbitrarily close to singular. -/
theorem sign_spectral_floor {l : ℝ} (hl : l ∈ Set.Icc (0:ℝ) 1) (hu : l ≤ 1/2) :
    (2*l) • (1 : CMatrix Bool) ≤ (signFactor l)ᴴ * signFactor l := by
  have hh := (posSemidef_conjTranspose_mul_self (signFactor l)).isHermitian
  rw [← inFrame_mono_iff hh.eigenvectorUnitary,inFrame_smul,inFrame_one,
    hermitian_frame hh,← realDiag_one Bool,realDiag_smul]
  apply realDiag_mono
  intro i
  have he : (hh.eigenvalues i : ℂ) ∈ ((signFactor l)ᴴ * signFactor l).charpoly.roots := by
    rw [hh.roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
  rw [sign_eigenvalues hl] at he
  simp only [Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton,Complex.ofReal_inj] at he
  rcases he with h|h <;> rw [h] <;> linarith

end StrongAdditivity.IntegralProbe
