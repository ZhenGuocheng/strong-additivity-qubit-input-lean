import StrongAdditivity.FrameOrder

/-! # Resolvent control on a positive direction of a matrix pencil -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]

def green (X : CMatrix A) (z : ℝ) := (X + z • (1 : CMatrix A))⁻¹

def greenGap (X T : CMatrix A) (z : ℝ) := green X z - green (X + T) z

def GreenControl (X T : CMatrix A) (δ : ℝ) :=
  ∀ z : ℝ, 0 < z → z • greenGap X T z ≤ δ • (1 : CMatrix A)

variable {X T : CMatrix A} {z : ℝ}

theorem green_pd (hx : 0 ≤ X) (hz : 0 < z) : (green X z).PosDef :=
  (PosDef.posSemidef_add (nonneg_iff_posSemidef.mp hx) (PosDef.one.smul hz)).inv

theorem green_gap_lower (hx : 0 ≤ X) (ht : 0 ≤ T) (hz : 0 < z) :
    green (X + T) z * T * green (X + T) z ≤ greenGap X T z := by
  have h₁ := PosDef.posSemidef_add (nonneg_iff_posSemidef.mp hx) (PosDef.one.smul hz)
  have h₂ := PosDef.posSemidef_add (nonneg_iff_posSemidef.mp (add_nonneg hx ht)) (PosDef.one.smul hz)
  simpa only [add_sub_add_right_eq_sub, add_sub_cancel_left, green, greenGap] using inv_gap h₁ h₂

theorem expectation_adj (U : BasisU A) (i : A) (M : CMatrix A) :
    expectation U i Mᴴ = expectation U i M := by
  simp [expectation]

theorem green_pair (hx : 0 ≤ X) (ht : 0 ≤ T) {U : BasisU A} {d : A → ℝ}
    (he : inFrame U (T - X) = realDiag d) (i : A) (hi : 0 < d i) :
    let R := green (X + T) (d i)
    expectation U i (R * T) + expectation U i (T * R) = 1 := by
  let R := green (X + T) (d i)
  have hr : R.IsHermitian := (green_pd (add_nonneg hx ht) hi).isHermitian
  have ht' := (nonneg_iff_posSemidef.mp ht).isHermitian
  have ha : expectation U i (T * R) = expectation U i (R * T) := by
    rw [← expectation_adj U i (R * T), Matrix.conjTranspose_mul, hr.eq, ht'.eq]
  have hb : expectation U i (R * (T - X)) = d i * expectation U i R := by
    rw [expectation, expectation, inFrame_mul, he, realDiag, Matrix.mul_diagonal,
      mul_comm, Complex.re_ofReal_mul]
  have hc : R * (X + T + d i • (1 : CMatrix A)) = 1 :=
    pd_inv_mul (PosDef.posSemidef_add (nonneg_iff_posSemidef.mp (add_nonneg hx ht))
      (PosDef.one.smul hi))
  have hd := congrArg (expectation U i) hc
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, expectation_add,
    expectation_add, expectation_smul, expectation_one] at hd
  rw [Matrix.mul_sub, expectation_sub] at hb
  change expectation U i (R * T) + expectation U i (T * R) = 1
  linarith

theorem green_direction (hx : 0 ≤ X) (ht : 0 ≤ T) {δ : ℝ} (hδ : 0 < δ)
    (hc : GreenControl X T δ) {U : BasisU A} {d : A → ℝ}
    (he : inFrame U (T - X) = realDiag d) (i : A) (hi : 0 < d i) :
    d i ≤ 4 * δ * expectation U i T := by
  let R := green (X + T) (d i)
  have hr : R.IsHermitian := (green_pd (add_nonneg hx ht) hi).isHermitian
  have hb : d i • (R * T * R) ≤ δ • (1 : CMatrix A) :=
    (smul_le_smul_of_nonneg_left (green_gap_lower hx ht hi) hi.le).trans (hc _ hi)
  have hw := expectation_mono U i hb
  rw [expectation_smul, expectation_smul, expectation_one, mul_one] at hw
  have hpair : expectation U i (R * T) + expectation U i (T * R) = 1 :=
    green_pair hx ht he i hi
  let Q := (2 * δ) • (1 : CMatrix A) - d i • R
  have hq := expectation_nonneg U i
    ((nonneg_iff_posSemidef.mp ht).conjTranspose_mul_mul_same Q).nonneg
  unfold Q at hq
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    star_trivial, hr.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one, expectation_sub, expectation_smul] at hq
  apply le_of_mul_le_mul_left _ hδ
  nlinarith only [hq, mul_le_mul_of_nonneg_left hw hi.le,
    congrArg (fun a => 2 * δ * d i * a) hpair]

end StrongAdditivity
