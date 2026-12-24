import StrongAdditivity.MixingBounds

/-! # From the exact mixing gain to the logarithmic tail and the unregulated objective -/

noncomputable section
namespace StrongAdditivity.Paper
open Matrix QIT
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem weighted_log_le {x u : ℝ} (hx : 0 ≤ x) (hu : 0 < u) :
    x * Real.log u - phi x ≤ u-x := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using hu.le
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu hx)) hx.le
  rw [Real.log_div hu.ne' hx.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hx.ne',mul_one] at h
  exact h

theorem mass_tail {d e t : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (ht : 0 < t) (ht' : t ≤ 1) :
    phi (d+t*e) - phi d - phi (t*e) ≤ t*(1+|Real.log t|)*(d+e) := by
  rcases (add_nonneg hd (mul_nonneg ht.le he)).eq_or_lt with h | h
  · have ez : t*e = 0 := by linarith [mul_nonneg ht.le he]
    have dz : d = 0 := by linarith
    have : e = 0 := (mul_eq_zero.mp ez).resolve_left ht.ne'
    simp [this,dz]
  have h₁ := weighted_log_le hd h
  have h₂ := mul_le_mul_of_nonneg_left (weighted_log_le he h) ht.le
  rw [phi_mul t e,abs_of_nonpos (Real.log_nonpos ht.le ht')]
  unfold phi at *
  linarith only [h₁,h₂,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht.le hd)
    (Real.log_nonpos ht.le ht'),mul_le_of_le_one_left (mul_nonneg ht.le he) ht']

theorem tail_from_mix {A : Type} [Fintype A] [DecidableEq A] {X Y : CMatrix A}
    (hx : 0 ≤ X) (hy : 0 ≤ Y) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    |mixGain X (t • Y)| ≤ t * (1 + |Real.log t|) * (X.trace.re + Y.trace.re) := by
  obtain ⟨hn,hu⟩ := exact_mix hx (smul_nonneg ht.le hy)
  rw [abs_of_nonneg hn]
  rw [Matrix.trace_smul,Complex.smul_re,smul_eq_mul] at hu
  exact hu.trans (mass_tail (nonneg_iff_posSemidef.mp hx).trace_nonneg.1
    (nonneg_iff_posSemidef.mp hy).trace_nonneg.1 ht ht')

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    {K : I → Matrix B E ℂ} {Y : I → Matrix D F ℂ}

theorem gram_total (Y : I → Matrix D F ℂ) (hy : tupleMass Y = 1) :
    (∑ i, Y i * (Y i)ᴴ) = (pack Y hy).state.marginalB.marginalA.matrix := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    State.marginalA_matrix,State.marginalB_matrix,partialTraceB,partialTraceA,
    PureVector.state_matrix_apply,pack]
  exact Finset.sum_comm

theorem combined_gap (hk : OrthogonalMap K (fun _ => 1)) (hy : tupleMass Y = 1) :
    |G (combine K Y) - g (∑ i, Y i * (Y i)ᴴ)| ≤ Real.log (Fintype.card B) := by
  have h := conditional_abs (extended hk.toIso (pack Y hy))
  rw [conditional,extended_right,← abs_neg,neg_sub] at h
  have hg := G_combine hk.toIso (pack Y hy)
  rw [hk.columns_iso,blocks_pack] at hg
  rw [gram_total Y hy,g_state,hg,
    sub_neg_eq_add,add_comm,← sub_eq_add_neg]
  exact h

theorem objective_from_mix (hk : OrthogonalMap K (fun _ => 1))
    (C : CMatrix I) (hc : C.IsHermitian) (hy : tupleMass Y = 1) :
    |J₀ K C Y| ≤ Real.log (Fintype.card I) + Real.log (Fintype.card B) + ‖C‖ := by
  have ht : ∑ i, (Y i * (Y i)ᴴ).trace.re = 1 := by
    simp_rw [Matrix.trace_mul_comm (Y _) _]
    exact hy
  obtain ⟨hn,h₁,h₂⟩ := entropy_mixture (fun i => Y i * (Y i)ᴴ)
    (fun _ => (posSemidef_self_mul_conjTranspose _).nonneg) ht
  have hh : |g (∑ i, Y i * (Y i)ᴴ) - ∑ i, G (Y i)| ≤ Real.log (Fintype.card I) := by
    simp only [G]
    rw [abs_of_nonneg hn]
    exact h₁.trans h₂
  have hc' : |(blockCost C Y).re| ≤ ‖C‖ := by
    rw [← blocks_pack Y hy,blockCost_trace]
    exact operator_cost C hc _
  unfold J₀
  apply (abs_sub _ _).trans
  have h := combined_gap hk hy
  apply add_le_add _ hc'
  rw [add_comm (Real.log _)]
  exact (abs_sub_le _ (g (∑ i, Y i * (Y i)ᴴ)) _).trans (add_le_add h hh)

end StrongAdditivity.Paper
