import StrongAdditivity.KernelProjection
import StrongAdditivity.LinkWindow
import StrongAdditivity.PolarFloor

/-! # Kernel inclusion forced by the half-to-one part of the penalty -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X E T H : CMatrix A} {s r L : ℝ}
variable {W : CMatrix A}

/-- The average over signs upper-bounds this link by a quadratic term.
Dividing by the negative quantity s log s reverses the inequality. -/
theorem kernel_link (hx : 0 ≤ X) (he : 0 ≤ E) (hw : X*W = 0)
    (hb : ∀ s : ℝ, 0 < s → link (X+s • (W*Wᴴ)) E ≤ link X E + s*L) :
    E * W = 0 := by
  let H := X + (1/2:ℝ) • E
  have hh : 0 ≤ H := add_nonneg hx (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) he)
  have ht := (posSemidef_self_mul_conjTranspose W).nonneg
  have lim := (ker_coefficient hh ht).sub (ker_coefficient hx ht)
  have hu : 0 ≤ trPair (W*Wᴴ) (kerPart H) - trPair (W*Wᴴ) (kerPart X) := by
    apply le_of_tendsto_of_tendsto (Real.tendsto_log_nhdsGT_zero.const_div_atBot (2*L)) lim
    filter_upwards [self_mem_nhdsWithin,Real.tendsto_log_nhdsGT_zero.eventually
      (eventually_lt_atBot 0)] with t hp hn
    have hs : 0 < t := hp
    have hh' := link_window hx he (smul_nonneg hs.le ht)
    have hv := hb t hs
    dsimp only [H]
    rw [← sub_div,← mul_div_mul_left (2*L) _ hs.ne']
    apply div_le_div_of_nonpos_of_le (mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_lt hn))
    linarith only [hh',hv]
  rw [(ker_pair_eq (nonneg_iff_posSemidef.mp hx).isHermitian W).mpr hw] at hu
  have hz : H*W = 0 := by
    by_contra h
    exact (ker_pair_lt (nonneg_iff_posSemidef.mp hh).isHermitian h).not_ge (sub_nonneg.mp hu)
  unfold H at hz
  rw [Matrix.add_mul,hw,zero_add,Matrix.smul_mul] at hz
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

omit [DecidableEq A] in
theorem gram_zero_iff (Y W : CMatrix A) : Y*Yᴴ*W = 0 ↔ Yᴴ*W = 0 := by
  constructor
  · intro he
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Y,he,Matrix.mul_zero]
  intro he
  rw [Matrix.mul_assoc,he,Matrix.mul_zero]

omit [DecidableEq A] in
theorem conj_zero {Y W : CMatrix A} (h : Y*Wᴴ = 0) : W*Yᴴ = 0 := by
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero]
    using congrArg Matrix.conjTranspose h

theorem polar_null {Y P : CMatrix A} {U : BasisU A}
    (hy : Y = CFC.sqrt (Y*Yᴴ) * (U : CMatrix A)) (hp : P.IsHermitian)
    (h : Y*Yᴴ*P = 0) :
    Y * (P * (U : CMatrix A))ᴴ = 0 ∧ Yᴴ * (P*(U : CMatrix A)) = 0 := by
  have hz := (gram_zero_iff Y P).mp h
  have hq : CFC.sqrt (Y*Yᴴ)*P = 0 := by
    have hs := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Y*Yᴴ))).isHermitian
    have ht := congrArg (fun Z => (U : CMatrix A) * Zᴴ * P) hy
    rw [Matrix.conjTranspose_mul,hs.eq,← Matrix.mul_assoc,
      show (U : CMatrix A)*(U : CMatrix A)ᴴ = 1 from U.2.2,
      Matrix.one_mul,Matrix.mul_assoc,hz,Matrix.mul_zero] at ht
    exact ht.symm
  refine ⟨?_,by rw [← Matrix.mul_assoc,hz,Matrix.zero_mul]⟩
  rw [Matrix.conjTranspose_mul,hp.eq,hy,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (U : CMatrix A),show (U : CMatrix A)*(U : CMatrix A)ᴴ = 1 from U.2.2,
    Matrix.mul_one,hq]

end StrongAdditivity.IntegralProbe
