import StrongAdditivity.MixBounds
import StrongAdditivity.Uniform
import StrongAdditivity.FlagOverlap
import StrongAdditivity.RelativeEntropyExample
import StrongAdditivity.TraceOrder

/-! # Binary and finite mixing gains and the exact operator-norm estimate -/

noncomputable section
namespace StrongAdditivity.Paper
open QIT Matrix Filter
open scoped MatrixOrder ComplexOrder Topology

section Mixing

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : CMatrix A}

/-- The sharp bound in the paper, including zero trace on either side. -/
theorem exact_mix (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    0 ≤ mixGain X Y ∧
    mixGain X Y ≤ phi (X.trace.re + Y.trace.re) - phi X.trace.re - phi Y.trace.re := by
  refine ⟨mixGain_nonneg hx hy, ?_⟩
  by_cases zx : X = 0
  · simp [zx, mixGain, g_zero, phi_zero]
  by_cases zy : Y = 0
  · simp [zy, mixGain, g_zero, phi_zero]
  have px := nonneg_iff_posSemidef.mp hx
  have py := nonneg_iff_posSemidef.mp hy
  have hd : 0 < X.trace.re := lt_of_le_of_ne px.trace_nonneg.1
    (State.posSemidef_trace_ne_zero_of_ne_zero px zx).symm
  have he : 0 < Y.trace.re := lt_of_le_of_ne py.trace_nonneg.1
    (State.posSemidef_trace_ne_zero_of_ne_zero py zy).symm
  let r := Y.trace.re / X.trace.re
  have hr : 0 < r := div_pos he hd
  have h := g_average hx (smul_nonneg (inv_pos.mpr hr).le hy) hr
  rw [smul_inv_smul₀ hr.ne', g_scale py.isHermitian, phi, Real.log_inv,
    Matrix.trace_smul, Complex.smul_re, smul_eq_mul,
    show r * (r⁻¹ * Y.trace.re) = Y.trace.re by rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul],
    show r * (r⁻¹ * -Real.log r * Y.trace.re + r⁻¹ * g Y) =
      -Real.log r * Y.trace.re + g Y by field_simp,
    show 1 + r = (X.trace.re + Y.trace.re) / X.trace.re by
      rw [add_div, div_self hd.ne'],
    Real.log_div (add_pos hd he).ne' hd.ne',
    show Real.log r = Real.log Y.trace.re - Real.log X.trace.re from Real.log_div he.ne' hd.ne'] at h
  unfold mixGain phi
  linarith only [h]

/-- A direct O(t (1 + |log t|)) bound on the same mixing term. -/
theorem logarithmic_mix (hx : 0 ≤ X) (hy : 0 ≤ Y) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    mixGain X (t • Y) ≤ t * (1 + |Real.log t|) * (X.trace.re + Y.trace.re) := by
  have d : 0 ≤ X.trace.re := (nonneg_iff_posSemidef.mp hx).trace_nonneg.1
  have e : 0 ≤ Y.trace.re := (nonneg_iff_posSemidef.mp hy).trace_nonneg.1
  have h : Real.log (1+t) ≤ t := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1+t by positivity)]
  rw [mixGain, g_scale (nonneg_iff_posSemidef.mp hy).isHermitian, phi,
    abs_of_nonpos (Real.log_nonpos ht.le ht')]
  linarith only [g_average hx hy ht, mul_le_mul_of_nonneg_right h d,
    mul_le_mul_of_nonneg_right (h.trans ht') (mul_nonneg ht.le e),
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht.le d) (Real.log_nonpos ht.le ht')]

end Mixing

section FiniteSums

open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A] {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
/-- The finite version of the mixing estimate, without trace normalization. -/
theorem mix_sum (X : I → CMatrix A) (hp : ∀ i, 0 ≤ X i) (s : Finset I) :
    0 ≤ g (∑ i ∈ s, X i) - ∑ i ∈ s, g (X i) ∧
    g (∑ i ∈ s, X i) - ∑ i ∈ s, g (X i) ≤
      phi (∑ i ∈ s, (X i).trace.re) - ∑ i ∈ s, phi (X i).trace.re := by
  induction s using Finset.induction_on with
  | empty => simp [g_zero, phi_zero]
  | @insert i s hi ih =>
    have h := exact_mix (hp i) (Finset.sum_nonneg (s := s) fun j _ => hp j)
    rw [mixGain, Matrix.trace_sum, Complex.re_sum] at h
    simp only [Finset.sum_insert hi]
    constructor
    · linarith only [h.1, ih.1]
    · linarith only [h.2, ih.2]

theorem entropy_mixture (X : I → CMatrix A) (hp : ∀ i, 0 ≤ X i)
    (h : ∑ i, (X i).trace.re = 1) :
    0 ≤ g (∑ i, X i) - ∑ i, g (X i) ∧
    g (∑ i, X i) - ∑ i, g (X i) ≤ -∑ i, phi (X i).trace.re ∧
    -∑ i, phi (X i).trace.re ≤ Real.log (Fintype.card I) := by
  have he := mix_sum X hp Finset.univ
  rw [h, show phi 1 = 0 by simp [phi], zero_sub] at he
  let p : Law I := ⟨fun i => (X i).trace.re, fun i =>
    (nonneg_iff_posSemidef.mp (hp i)).trace_nonneg.1, h⟩
  let : Nonempty I := by
    by_contra! hh
    simp at h
  have hu := divergence_nonneg p (equalLaw I) equalLaw_positive
  rw [uniform_divergence] at hu
  exact ⟨he.1, he.2, sub_nonneg.mp hu⟩

theorem operator_cost (H : CMatrix I) (hh : H.IsHermitian) (ρ : State I) :
    |charge H ρ.matrix| ≤ ‖H‖ := by
  have upper (X : CMatrix I) (hx : X.IsHermitian) : charge X ρ.matrix ≤ ‖X‖ := by
    have hl : X ≤ ‖X‖ • (1 : CMatrix I) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact IsSelfAdjoint.le_algebraMap_norm_self X (Matrix.isHermitian_iff_isSelfAdjoint.mp hx)
    have ht := trPair_mono ρ.pos.nonneg hl
    have ho : trPair ρ.matrix 1 = 1 := by rw [trPair, Matrix.mul_one, ρ.trace_re_eq_one]
    rw [trPair_smul, ho, mul_one, trPair_comm ρ.matrix X] at ht
    exact ht
  have h := upper (-H) hh.neg
  rw [norm_neg, charge, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re] at h
  exact abs_le.mpr ⟨neg_le.mp h, upper H hh⟩

theorem unregulated_bound {B E D F : Type} [Fintype B] [DecidableEq B] [Fintype E]
    [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    {K : I → Matrix B E ℂ} (hk : OrthogonalMap K (fun _ => 1))
    (C : CMatrix I) (hc : C.IsHermitian) (Y : I → Matrix D F ℂ) (hy : tupleMass Y = 1) :
    |J₀ K C Y| ≤ Real.log (Fintype.card I) + Real.log (Fintype.card B) + ‖C‖ := by
  rw [← hk.columns_iso, ← blocks_pack Y hy, J₀_eq]
  exact blockObjective_bounded _ (operator_cost C hc) _

end FiniteSums

end StrongAdditivity.Paper
