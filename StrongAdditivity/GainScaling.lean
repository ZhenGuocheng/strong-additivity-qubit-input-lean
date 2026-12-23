import StrongAdditivity.SignedGram

/-! # Homogeneity of the signed gain for arbitrary nonnegative six-tuples -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped ComplexOrder

theorem signed_energy (p : Slot → ℝ) (hp : 0 ≤ p) :
    hsSq (signedArray p) = ∑ i, p i := by
  rw [signedArray,signedReal,sixArray_energy]
  simp only [map_mul,orientation_norm,one_mul,Complex.normSq_ofReal,← sq,
    fun i => Real.sq_sqrt (show 0 ≤ p i from hp i)]

theorem signed_scale {a : ℝ} (ha : 0 ≤ a) (p : Slot → ℝ) :
    signedArray (a • p) = (Real.sqrt a : ℂ) • signedArray p := by
  rw [signedArray,signedReal,signedArray,signedReal,← sixArray_smul]
  congr 1
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,Real.sqrt_mul ha,Complex.ofReal_mul]
  ring

theorem scaled_G {a : ℝ} (ha : 0 ≤ a) (M : CMatrix Tri) :
    G ((Real.sqrt a : ℂ) • M) = phi a * hsSq M + a * G M := by
  rw [G_smul,Complex.normSq_ofReal,← sq,Real.sq_sqrt ha,← HS_sq,← ip_self]
  rfl

theorem gain_formula (p : Slot → ℝ) :
    gainAt 0 p = G (signedArray p) - ∑ i, phi (p i) := by
  rw [gainAt,regG,regGram,zero_smul,add_zero,G]

theorem gain_homogeneous {a : ℝ} (ha : 0 ≤ a) {p : Slot → ℝ} (hp : 0 ≤ p) :
    gainAt 0 (a • p) = a * gainAt 0 p := by
  rw [gain_formula,gain_formula,signed_scale ha,scaled_G ha,signed_energy p hp]
  simp only [Pi.smul_apply,smul_eq_mul,phi_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

end StrongAdditivity
