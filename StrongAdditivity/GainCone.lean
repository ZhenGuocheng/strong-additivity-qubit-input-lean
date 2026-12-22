import StrongAdditivity.SignedGram
import StrongAdditivity.SixJensen

/-! # Homogeneity and concavity for arbitrary nonnegative six-tuples -/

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

theorem cone_normalize {p : Slot → ℝ} (hp : 0 ≤ p) (h : p ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∃ x ∈ lawDomain Slot, p = m • x := by
  have hpos : 0 < ∑ i, p i := by
    apply (Finset.sum_pos' (fun i _ => show 0 ≤ p i from hp i))
    have he : ∃ i, p i ≠ 0 := by
      by_contra! he
      exact h (funext he)
    obtain ⟨i, hi⟩ := he
    exact ⟨i,Finset.mem_univ _,lt_of_le_of_ne (hp i) (Ne.symm hi)⟩
  let m := ∑ i, p i
  refine ⟨m,hpos,m⁻¹ • p,⟨fun i => mul_nonneg (inv_nonneg.mpr hpos.le) (hp i),?_⟩,?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ hpos.ne'
  · rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]

theorem gain_superadditive {p q : Slot → ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    gainAt 0 p + gainAt 0 q ≤ gainAt 0 (p + q) := by
  have hz : gainAt 0 0 = 0 := by
    simpa only [zero_smul,zero_mul] using gain_homogeneous (a := 0) le_rfl hp
  by_cases h : p = 0
  · simp [h,hz]
  by_cases h' : q = 0
  · simp [h',hz]
  obtain ⟨m,hm,x,hx,rfl⟩ := cone_normalize hp h
  obtain ⟨n,hn,y,hy,rfl⟩ := cone_normalize hq h'
  have hmn := add_pos hm hn
  have hm' := div_pos hm hmn
  have hn' := div_pos hn hmn
  have hc := gain_concave.2 hx hy hm'.le hn'.le
    (by rw [← add_div,div_self hmn.ne'])
  have hh := mul_le_mul_of_nonneg_left hc hmn.le
  have hx' : 0 ≤ x := hx.1
  have hy' : 0 ≤ y := hy.1
  rw [gain_homogeneous hm.le hx', gain_homogeneous hn.le hy']
  rw [← gain_homogeneous hmn.le (add_nonneg (smul_nonneg hm'.le hx') (smul_nonneg hn'.le hy')),
    smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hmn.ne',mul_div_cancel₀ _ hmn.ne',
    smul_eq_mul,smul_eq_mul,mul_add,← mul_assoc,← mul_assoc (m+n) (n/(m+n)),
    mul_div_cancel₀ _ hmn.ne',mul_div_cancel₀ _ hmn.ne'] at hh
  exact hh

theorem gain_concave_cone : ConcaveOn ℝ (Set.Ici (0 : Slot → ℝ)) (gainAt 0) := by
  refine ⟨convex_Ici _,?_⟩
  intro p hp q hq a b ha hb _
  have h := gain_superadditive (smul_nonneg ha (Set.mem_Ici.mp hp)) (smul_nonneg hb (Set.mem_Ici.mp hq))
  rw [gain_homogeneous ha hp,gain_homogeneous hb hq] at h
  exact h

end StrongAdditivity
