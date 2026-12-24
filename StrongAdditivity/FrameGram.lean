import StrongAdditivity.FrameColumns

/-! # The common and private contributions to the flag Gram matrix -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace CoefficientFrame
open scoped Kronecker MatrixOrder ComplexOrder

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [Fintype E]
    {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] {a : ℝ}

theorem overlap (ha : 0 ≤ a) (ha' : a ≤ 1) (i j : I) :
    (∑ z, star (flagVector a i z) * flagVector a j z) =
      ((1-a : ℝ) : ℂ) + if i = j then (a : ℂ) else 0 := by
  have hf : ((√(1-a) : ℝ) : ℂ) * (√(1-a) : ℝ) = ↑(1-a) := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (sub_nonneg.mpr ha')]
  have hg : ((√a : ℝ) : ℂ) * (√a : ℝ) = a := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt ha]
  simp [Fintype.sum_option,flagVector,hf,mul_ite,eq_comm]
  split <;> simp [hg]

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem pair (L : ∀ i, Matrix B (A i) ℂ) (i j : I) (x : A i) (y : A j) :
    ((frame a L)ᴴ * frame a L) ⟨i,x⟩ ⟨j,y⟩ =
    (∑ z, star (flagVector a i z) * flagVector a j z) * ((L i)ᴴ * L j) x y := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,frame,Matrix.of_apply,
    Fintype.sum_prod_type,star_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

omit [∀ i, Fintype (A i)] in
theorem gram (L : ∀ i, Matrix B (A i) ℂ) (hl : ∀ i, (L i)ᴴ * L i = 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (frame a L)ᴴ * frame a L = a • (1:CMatrix (Σ i, A i)) +
      (1-a) • ((plain L)ᴴ * plain L) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [pair,overlap ha ha',Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply]
  change _ = a • (1:CMatrix (Σ i, A i)) ⟨i,x⟩ ⟨j,y⟩ +
    (1-a) • ((L i)ᴴ * L j) x y
  by_cases h : i = j
  · subst j
    simp only [hl,Matrix.one_apply,Sigma.mk.injEq,heq_eq_eq,true_and,
      ↓reduceIte,Complex.real_smul]
    ring
  · simp [h,Complex.real_smul]

theorem lower (L : ∀ i, Matrix B (A i) ℂ) (hl : ∀ i, (L i)ᴴ * L i = 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    a • (1:CMatrix (Σ i, A i)) ≤ (frame a L)ᴴ * frame a L := by
  rw [gram L hl ha ha']
  exact le_add_of_nonneg_right (smul_nonneg (sub_nonneg.mpr ha')
    (posSemidef_conjTranspose_mul_self _).nonneg)

end CoefficientFrame

end StrongAdditivity
