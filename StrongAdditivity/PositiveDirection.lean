import StrongAdditivity.PencilGap
import StrongAdditivity.ParallelSum

/-! # Resolvent lower bound on each positive eigendirection of T minus D -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X E T H : CMatrix A} {s r L : ℝ}
variable {z b t w : ℝ}

theorem green_pair_interval (hx : 0 ≤ X) (ht : 0 ≤ T) {U : BasisU A} {d : A → ℝ}
    (he : inFrame U (T - X) = realDiag d) (i : A) (hz : 0 < z) (hz' : z ≤ d i) :
    let R := green (X + T) z
    1 ≤ expectation U i (R * T) + expectation U i (T * R) := by
  let R := green (X + T) z
  have hr : R.IsHermitian := (green_pd (add_nonneg hx ht) hz).isHermitian
  have ht' := (nonneg_iff_posSemidef.mp ht).isHermitian
  have ha : expectation U i (T * R) = expectation U i (R * T) := by
    rw [← expectation_adj U i (R * T), Matrix.conjTranspose_mul, hr.eq, ht'.eq]
  have hb : expectation U i (R * (T - X)) = d i * expectation U i R := by
    rw [expectation, expectation, inFrame_mul, he, realDiag, Matrix.mul_diagonal,
      mul_comm, Complex.re_ofReal_mul]
  have hc : R * (X + T + z • (1 : CMatrix A)) = 1 :=
    pd_inv_mul (PosDef.posSemidef_add (nonneg_iff_posSemidef.mp (add_nonneg hx ht))
      (PosDef.one.smul hz))
  have hd := congrArg (expectation U i) hc
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, expectation_add,
    expectation_add, expectation_smul, expectation_one] at hd
  rw [Matrix.mul_sub, expectation_sub] at hb
  change 1 ≤ expectation U i (R * T) + expectation U i (T * R)
  have hn : 0 ≤ expectation U i R := expectation_nonneg U i (green_pd (add_nonneg hx ht) hz).posSemidef.nonneg
  linarith [mul_le_mul_of_nonneg_right hz' hn]

theorem green_eigen_lower (hx : 0 ≤ X) (ht : 0 ≤ T) {U : BasisU A} {d : A → ℝ}
    (he : inFrame U (T - X) = realDiag d) (i : A) (hz : 0 < z) (hz' : z ≤ d i) :
    1 ≤ 4 * expectation U i T * expectation U i (greenGap X T z) := by
  let R := green (X+T) z
  let a := expectation U i T
  have ha : 0 ≤ a := expectation_nonneg U i ht
  have ha' : 0 < a := by
    have h₀ : 0 < expectation U i (T-X) := (hz.trans_le hz').trans_eq
      (expectation_diag U i he).symm
    exact h₀.trans_le (expectation_mono U i (sub_le_self _ hx))
  have hr : R.IsHermitian := (green_pd (add_nonneg hx ht) hz).isHermitian
  have hpair : 1 ≤ expectation U i (R*T) + expectation U i (T*R) :=
    green_pair_interval hx ht he i hz hz'
  let Q := (1 : CMatrix A) - (2*a) • R
  have hq := expectation_nonneg U i
    ((nonneg_iff_posSemidef.mp ht).conjTranspose_mul_mul_same Q).nonneg
  unfold Q at hq
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    star_trivial,hr.eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_one,expectation_sub,expectation_smul] at hq
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (expectation_mono U i (green_gap_lower hx ht hz))
    (mul_nonneg (by norm_num) ha))
  change 1 ≤ 4 * a * expectation U i (R * T * R)
  apply le_of_mul_le_mul_left _ ha'
  have he' : expectation U i T = a := rfl
  nlinarith only [hq,he',mul_le_mul_of_nonneg_left hpair ha]

end StrongAdditivity.IntegralProbe
