import StrongAdditivity.ProbeSlots

/-! # Lower Gram bounds before and after a change of the right labels -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {I : Type} [DecidableEq I] {i k : I} {X Z : CMatrix Bool} {x y : ℝ}
variable [Fintype I] {a : ℝ}

def Lower (K : I → CMatrix Bool) (a : ℝ) : Prop :=
  ∀ {D F : Type} [Fintype D] [Fintype F] (Y : I → Matrix D F ℂ) (i : I),
    (K i * (K i)ᴴ) ⊗ₖ (a • (Y i * (Y i)ᴴ)) ≤ combine K Y * (combine K Y)ᴴ

omit [DecidableEq I] in
theorem Lower.control {K : I → CMatrix Bool} (hl : Lower K a) (ha : 0 < a) :
    GramControl K a := by
  intro D F _ _ Y Z r hr h
  have hh (i : I) : (K i ⊗ₖ Z i) * (K i ⊗ₖ Z i)ᴴ ≤
      (r/a) • (combine K Y * (combine K Y)ᴴ) := by
    rw [conjTranspose_kronecker,← Matrix.mul_kronecker_mul]
    apply (tensor_mono_left (posSemidef_self_mul_conjTranspose _).nonneg (h i)).trans
    apply le_trans _ (smul_le_smul_of_nonneg_left (hl Y i) (div_nonneg hr ha.le))
    rw [Matrix.kronecker_smul,Matrix.kronecker_smul,smul_smul,div_mul_cancel₀ _ ha.ne']
  apply (gram_of_sum fun i => K i ⊗ₖ Z i).trans
  have hh' := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ] at hh'
  rw [gramFactor,sq,mul_smul,mul_smul]
  exact smul_le_smul_of_nonneg_left hh' (by positivity)

theorem separate_gram (i k : I) (ho : X * Zᴴ = 0)
    {D F : Type} [Fintype F] (Y : I → Matrix D F ℂ) :
    combine (slots i k X Z) Y * (combine (slots i k X Z) Y)ᴴ =
      (X * Xᴴ) ⊗ₖ (Y i * (Y i)ᴴ) + (Z * Zᴴ) ⊗ₖ (Y k * (Y k)ᴴ) := by
  have ho' : Z * Xᴴ = 0 := by
    simpa only [Matrix.conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero] using
      congrArg Matrix.conjTranspose ho
  simp only [combine_slots,conjTranspose_add,conjTranspose_kronecker,Matrix.add_mul,
    Matrix.mul_add,← Matrix.mul_kronecker_mul,ho,ho',zero_kronecker,add_zero,zero_add]

theorem separate_lower (h : i ≠ k) (ho : X * Zᴴ = 0) :
    Lower (slots i k X Z) 1 := by
  intro D F _ _ Y l
  rw [separate_gram _ _ ho,one_smul]
  by_cases hl : l = i
  · subst l
    rw [slots_left h]
    exact le_add_of_nonneg_right ((posSemidef_self_mul_conjTranspose _).kronecker
      (posSemidef_self_mul_conjTranspose _)).nonneg
  by_cases hk : l = k
  · subst l
    rw [slots_right h]
    exact le_add_of_nonneg_left ((posSemidef_self_mul_conjTranspose _).kronecker
      (posSemidef_self_mul_conjTranspose _)).nonneg
  rw [slots_zero hl hk,Matrix.zero_mul,zero_kronecker,← separate_gram _ _ ho]
  exact (posSemidef_self_mul_conjTranspose _).nonneg

omit [Fintype I] in
theorem right_slots (i k : I) (X Z R : CMatrix Bool) (l : I) :
    slots i k (X * R) (Z * R) l = slots i k X Z l * R := by
  simp only [slots,Matrix.add_mul,ite_mul,Matrix.zero_mul]

theorem right_lower (h : i ≠ k) (ho : X * Zᴴ = 0)
    {R : CMatrix Bool} (ha : 0 ≤ a) (hr : a • (1 : CMatrix Bool) ≤ R * Rᴴ)
    (hx : X * R * (X * R)ᴴ = X * Xᴴ) (hz : Z * R * (Z * R)ᴴ = Z * Zᴴ) :
    Lower (slots i k (X * R) (Z * R)) a := by
  intro D F _ _ Y l
  classical
  let V := combine (slots i k X Z) Y
  have hl : slots i k (X * R) (Z * R) l * (slots i k (X * R) (Z * R) l)ᴴ =
      slots i k X Z l * (slots i k X Z l)ᴴ := by
    by_cases hi : l = i
    · subst l; rw [slots_left h,slots_left h,hx]
    by_cases hk : l = k
    · subst l; rw [slots_right h,slots_right h,hz]
    rw [slots_zero hi hk,slots_zero hi hk]
  have he : combine (slots i k (X * R) (Z * R)) Y = V * (R ⊗ₖ (1 : CMatrix F)) := by
    unfold V
    rw [combine_slots,combine_slots,Matrix.add_mul,← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.mul_one]
  rw [hl,Matrix.kronecker_smul,he,conjTranspose_mul,conjTranspose_kronecker,
    conjTranspose_one,Matrix.mul_assoc V,← Matrix.mul_assoc (R ⊗ₖ _),← Matrix.mul_kronecker_mul,
    Matrix.one_mul,← Matrix.mul_assoc]
  have ht := conj_mono' (tensor_mono_right (show 0 ≤ (1 : CMatrix F) from zero_le_one) hr) V
  rw [Matrix.smul_kronecker,one_kronecker_one,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at ht
  have hi := separate_lower h ho Y l
  rw [one_smul] at hi
  exact (smul_le_smul_of_nonneg_left hi ha).trans ht

end StrongAdditivity.IntegralProbe
