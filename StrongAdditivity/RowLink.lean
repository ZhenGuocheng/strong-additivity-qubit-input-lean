import StrongAdditivity.Regulation
import StrongAdditivity.BlockTaylor

/-! # A weighted horizontal pair as an orthogonal coefficient map -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped Kronecker

variable {I D F : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype F]
    {i j : I} {t : ℝ}

def rowLink (i j : I) (t : ℝ) (k : I) : Matrix Unit Bool ℂ :=
  Matrix.of fun _ b => if b then (if k = j then (↑√t : ℂ) else 0) else (if k = i then 1 else 0)

def linkWeights (i j : I) (t : ℝ) (k : I) :=
  (if k = i then 1 else 0) + (if k = j then t else 0)

omit [Fintype I] in
theorem rowLink_orthogonal (i j : I) (ht : 0 ≤ t) :
    OrthogonalMap (rowLink i j t) (linkWeights i j t) := by
  intro k l
  have he : (↑√t : ℂ) * ↑√t = ↑t := by rw [← Complex.ofReal_mul,Real.mul_self_sqrt ht]
  rw [hsInner_apply]
  by_cases h : k = l
  · subst l
    simp only [rowLink,linkWeights,Matrix.of_apply,Fintype.sum_unique,
      Fintype.sum_bool, Bool.false_eq_true,↓reduceIte]
    split_ifs <;> simp [he,add_comm]
  by_cases h₁ : k = i
  · subst i
    by_cases h₂ : k = j
    · subst j
      simp [rowLink,h,Ne.symm h]
    simp [rowLink,h,Ne.symm h,h₂]
  by_cases h₂ : k = j
  · subst j
    simp [rowLink,h,Ne.symm h,h₁]
  simp [rowLink,h,h₁,h₂]

omit [Fintype I] in
theorem linkWeights_le (h : i ≠ j) (ht : t ≤ 1) (k : I) : linkWeights i j t k ≤ 1 := by
  by_cases hi : k = i
  · subst k
    simp [linkWeights,h]
  by_cases hj : k = j
  · subst k
    simpa [linkWeights,hi] using ht
  simp [linkWeights,hi,hj]

omit [Fintype D] [Fintype F] in
theorem rowLink_left (i j : I) (t : ℝ) (Y : I → Matrix D F ℂ) (x : Unit × D) (y : F) :
    combine (rowLink i j t) Y x (false,y) = Y i x.2 y := by
  simp [combine_tensor,Matrix.sum_apply,rowLink,ite_mul]

omit [Fintype D] [Fintype F] in
theorem rowLink_right (i j : I) (t : ℝ) (Y : I → Matrix D F ℂ) (x : Unit × D) (y : F) :
    combine (rowLink i j t) Y x (true,y) = (↑√t : ℂ) * Y j x.2 y := by
  simp [combine_tensor,Matrix.sum_apply,rowLink,ite_mul]

omit [Fintype D] in
theorem rowLink_gram (i j : I) (ht : 0 ≤ t) (Y : I → Matrix D F ℂ) :
    combine (rowLink i j t) Y * (combine (rowLink i j t) Y)ᴴ =
      (1 : CMatrix Unit) ⊗ₖ (Y i * (Y i)ᴴ + t • (Y j * (Y j)ᴴ)) := by
  ext ⟨⟨⟩,x⟩ ⟨⟨⟩,y⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type,rowLink_left,rowLink_right,
    Complex.real_smul,Finset.mul_sum]
  have he : (↑√t : ℂ)^2 = ↑t := by rw [← Complex.ofReal_pow, Real.sq_sqrt ht]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [← he]
  ring

end StrongAdditivity
