import StrongAdditivity.Gain
import StrongAdditivity.BlockForm

/-! # Independence of the choice of column signs in the six-block bound -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

def complexify (L : Matrix Tri Tri ℝ) : CMatrix Tri := L.map Complex.ofReal

/-- The two real entries in each column have opposite weak signs. -/
structure ColumnSigns (L : Matrix Tri Tri ℝ) (p : Slot → ℝ) : Prop where
  diagonal : ∀ i, L i i = 0
  modulus : ∀ s, |L (position s).1 (position s).2| = Real.sqrt (p s)
  opposite : ∀ i k j, i ≠ k → L i j * L k j ≤ 0

variable {L : Matrix Tri Tri ℝ} {p : Slot → ℝ}

theorem ColumnSigns.entry (h : ColumnSigns L p) (s : Slot) :
    signedArray p (position s).1 (position s).2 =
      orientation s.2 * (|L (position s).1 (position s).2| : ℝ) := by
  rw [h.modulus,signedArray,signedReal,six_on]

theorem signed_product (a b : Bool) (ha : a ≠ b) (x y : ℝ) (hxy : x * y ≤ 0) :
    (orientation a * (|x| : ℝ)) * star (orientation b * (|y| : ℝ)) = (x:ℂ) * star (y:ℂ) := by
  have h : (|x|:ℝ) * |y| = -(x*y) := (abs_mul x y).symm.trans (abs_of_nonpos hxy)
  have hc := congrArg Complex.ofReal h
  rw [Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_mul] at hc
  cases a <;> cases b <;> simp [orientation] at ha ⊢ <;> linear_combination -hc

theorem ColumnSigns.gram_term (h : ColumnSigns L p) (i k j : Tri) :
    signedArray p i j * star (signedArray p k j) =
      complexify L i j * star (complexify L k j) := by
  by_cases hi : i = j
  · subst i
    simp [complexify,h.diagonal,signedArray,signedReal,six_off]
  by_cases hk : k = j
  · subst k
    simp [complexify,h.diagonal,signedArray,signedReal,six_off]
  obtain ⟨s,hs⟩ := position_covers i j hi
  have hsi := h.entry s
  rw [hs] at hsi
  change signedArray p i j = orientation s.2 * (|L i j|:ℝ) at hsi
  by_cases he : i = k
  · subst k
    rw [hsi]
    cases h2 : s.2 <;> simp [orientation,complexify,← Complex.ofReal_mul,abs_mul_abs_self]
  obtain ⟨t,ht⟩ := position_covers k j hk
  have htk := h.entry t
  rw [ht] at htk
  change signedArray p k j = orientation t.2 * (|L k j|:ℝ) at htk
  have hst : s ≠ t := by
    rintro rfl
    exact he (Prod.mk.inj (hs.symm.trans ht)).1
  rw [hsi,htk]
  exact signed_product s.2 t.2 (column_sign s t hst (by rw [hs,ht])) _ _ (h.opposite i k j he)

theorem ColumnSigns.gram (h : ColumnSigns L p) :
    signedArray p * (signedArray p)ᴴ = complexify L * (complexify L)ᴴ := by
  ext i k
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ => h.gram_term i k j

theorem ColumnSigns.G_eq (h : ColumnSigns L p) : G (complexify L) = G (signedArray p) := by
  rw [G,G,h.gram]

theorem ColumnSigns.energy (h : ColumnSigns L p) (hp : ∀ s, 0 ≤ p s) :
    hsSq (complexify L) = ∑ s, p s := by
  have he : hsSq (complexify L) = hsSq (signedArray p) :=
    congrArg (fun M : CMatrix Tri => M.trace.re) h.gram.symm
  rw [he,signedArray,signedReal,sixArray_energy]
  simp only [map_mul,orientation_norm,one_mul,Complex.normSq_ofReal,← sq,
    fun i => Real.sq_sqrt (hp i)]

end StrongAdditivity
