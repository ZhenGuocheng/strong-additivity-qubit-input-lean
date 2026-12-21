import StrongAdditivity.FlagVector
import StrongAdditivity.OptimalPhaseBound

/-! # Extracting one summand using its private flag -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {I B E : Type} [DecidableEq I] [Fintype I] [Fintype B] [Fintype E]
    {K : I → Matrix B E ℂ} {a : ℝ}

def privateProj (i : I) : CMatrix (Option I) :=
  Matrix.diagonal (fun x => if x = some i then 1 else 0)

omit [Fintype I] in
theorem private_self (i : I) : (privateProj i)ᴴ = privateProj i := by
  simp [privateProj]

theorem private_sq (i : I) : privateProj i * privateProj i = privateProj i := by
  ext x y
  rw [privateProj,Matrix.mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> simp_all

theorem private_zero (a : ℝ) {i j : I} (h : j ≠ i) :
    flagProj a j * privateProj i = 0 := by
  ext x y
  rw [privateProj,Matrix.mul_diagonal,Matrix.zero_apply]
  split
  · subst y
    simp [flagProj,rankOneMatrix_apply,flagVector,h]
  · simp

theorem private_scale (ha : 0 ≤ a) (i : I) :
    flagProj a i * privateProj i * flagProj a i = a • flagProj a i := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [privateProj,Matrix.mul_diagonal,
    mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  simp only [flagProj, rankOneMatrix_apply,flagVector, ↓reduceIte,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_apply,Complex.real_smul]
  have h : (↑√a : ℂ)^2 = a := by rw [← Complex.ofReal_pow,Real.sq_sqrt ha]
  rw [← h]
  ring

theorem wide_gram_nonneg {D F : Type} [Fintype F] (X : Matrix D F ℂ) :
    0 ≤ X * Xᴴ := by
  apply nonneg_iff_posSemidef.mpr
  refine ⟨by rw [IsHermitian,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose],?_⟩
  intro u
  let v (j : F) := ∑ i ∈ u.support, star (u i) * X i j
  have h : 0 ≤ ∑ j, v j * star (v j) :=
    Finset.sum_nonneg fun j _ => mul_star_self_nonneg _
  apply h.trans_eq
  simp only [Finsupp.sum,Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.mul_sum,
    Finset.sum_mul,v,star_sum,star_mul,star_star]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem projection_shrink {D F : Type} [Fintype F] (X : Matrix D F ℂ) (P : CMatrix F)
    (hp : Pᴴ = P) (hp' : P*P = P) : X * P * (X * P)ᴴ ≤ X * Xᴴ := by
  have h := wide_gram_nonneg (X-X*P)
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,hp,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_sub,← Matrix.mul_assoc X P,← Matrix.mul_assoc (X*P) P,
    Matrix.mul_assoc X P P,hp',sub_self,sub_zero] at h
  rw [Matrix.conjTranspose_mul,hp,← Matrix.mul_assoc (X*P) P,
    Matrix.mul_assoc X P P,hp']
  exact sub_nonneg.mp h

end StrongAdditivity
