import StrongAdditivity.DirectSum

/-! # Homogeneity of the scalar problem, including the origin -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]

omit [DecidableEq I] in
theorem mass_normSq (v : I → ℂ) : mass v = ∑ i, Complex.normSq (v i) := by
  simp only [mass, Matrix.trace, Matrix.diag_apply, rankOneMatrix_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => congrArg Complex.re (Complex.mul_conj (v i))

theorem sqrt_smul_normalized [Nonempty I] (v : I → ℂ) :
    (Real.sqrt (mass v) : ℂ) • (normalized v).amp = v := by
  rcases (mass_nonneg v).eq_or_lt with h | h
  · rw [← h, Real.sqrt_zero, Complex.ofReal_zero, zero_smul]
    exact ((mass_zero_iff v).mp h.symm).symm
  rw [normalized, dite_eq_left h]
  change (Real.sqrt (mass v) : ℂ) • (((Real.sqrt (mass v))⁻¹ : ℝ) : ℂ) • v = v
  rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr h).ne',
    Complex.ofReal_one, one_smul]

omit [DecidableEq B] [DecidableEq E] in
theorem hsInner_coeff (v w : B × E → ℂ) :
    hsInner (coeff v) (coeff w) = star v ⬝ᵥ w := by
  rw [hsInner_apply, dotProduct, Fintype.sum_prod_type]
  rfl

theorem scalar_norm (V : ReferenceIsometry I (B × E)) (x : PureVector I) :
    hsInner (scalarCombine (columns V) x.amp) (scalarCombine (columns V) x.amp) = 1 := by
  rw [scalarCombine_eq, hsInner_coeff, ket_norm]

omit [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
theorem scalarCombine_smul (K : I → Matrix B E ℂ) (v : I → ℂ) (c : ℂ) :
    scalarCombine K (c • v) = c • scalarCombine K v := by
  simp only [scalarCombine, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

omit [DecidableEq I] in
theorem quadratic_smul (C : CMatrix I) (v : I → ℂ) (c : ℂ) :
    (∑ i, ∑ j, C i j * (star ((c • v) i) * (c • v) j)).re =
      Complex.normSq c * (∑ i, ∑ j, C i j * (star (v i) * v j)).re := by
  rw [← Complex.re_ofReal_mul]
  apply congrArg Complex.re
  simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul, star_mul,
    ← show c * star c = (Complex.normSq c : ℂ) from Complex.mul_conj c]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem Jscalar_smul_ket (V : ReferenceIsometry I (B × E)) (C : CMatrix I)
    (x : PureVector I) (c : ℂ) :
    Jscalar (columns V) C (c • x.amp) = Complex.normSq c * Jscalar (columns V) C x.amp := by
  rw [Jscalar, Jscalar, scalarCombine_smul, G_smul, scalar_norm, Complex.one_re, quadratic_smul]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, phi_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← mass_normSq, mass_ket, ← Finset.mul_sum]
  ring

theorem Jscalar_normalized [Nonempty I] (V : ReferenceIsometry I (B × E)) (C : CMatrix I)
    (v : I → ℂ) :
    Jscalar (columns V) C v = mass v * scalarObjective V C (normalized v) := by
  have he := Jscalar_smul_ket V C (normalized v) (Real.sqrt (mass v))
  rw [sqrt_smul_normalized, Jscalar_eq, Complex.normSq_ofReal, ← sq,
    Real.sq_sqrt (mass_nonneg v)] at he
  exact he

end StrongAdditivity
