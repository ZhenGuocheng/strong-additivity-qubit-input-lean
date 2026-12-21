import StrongAdditivity.FitDirection

/-! # Bounds on the mass of a direction and of its spectral difference -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  {u : Regulation I} {Y N W D T Z : I → CMatrix A} {a r c : ℝ} {S : GainMap I}

omit [DecidableEq A] in
theorem RelativeGram.mass_le {V Z : CMatrix A} (h : RelativeGram V Z c) :
    hsSq Z ≤ c * hsSq V := by
  have he := trace_mono_re h.left
  rw [Matrix.trace_smul,Complex.smul_re,smul_eq_mul] at he
  exact he

omit [DecidableEq I] [DecidableEq A] in
theorem relative_mass (h : ∀ i, RelativeGram (Y i) (Z i) c) :
    tupleMass Z ≤ c * tupleMass Y := by
  rw [tupleMass_eq,tupleMass_eq,Finset.mul_sum]
  simp only [HS_sq]
  exact Finset.sum_le_sum fun i _ => (h i).mass_le

omit [DecidableEq I] in
theorem omega_mass (h : ∀ i, RelativeGram (Y i) (Z i) c) (hc : 0 < c) :
    tupleMass (omegaBlocks Y Z) ≤ 16 * c * tupleMass Y := by
  rw [tupleMass_eq,tupleMass_eq,Finset.mul_sum]
  simp only [HS_sq]
  exact Finset.sum_le_sum fun i _ => logDiff_mass (h i) hc

omit [DecidableEq I] in
theorem omega_change (hz : ∀ i, RelativeGram (Y i) (Z i) c)
    (hd : ∀ i, RelativeGram (Y i) (D i) c) (hc : 0 < c)
    {t : ℝ} (ht : 0 < t) (he : √(tupleMass (Z-D)) ≤ t) :
    tupleMass (omegaBlocks Y Z - omegaBlocks Y D) ≤ 4*t * (Fintype.card I + 2*(4*c)*tupleMass Y) := by
  rw [tupleMass_eq,tupleMass_eq]
  simp only [Pi.sub_apply,HS_sq,omegaBlocks,← logDiff_sub]
  have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    logDiff_small ((hz i).sub (hd i)) (by positivity) ht ((HS_le_mass (Z-D) i).trans he)
  simpa only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one] using hb

theorem GainMap.residual_le (hg : S.Relative Y Z c) (hc : 0 < c) :
    HS (S.residual Y Z) ≤ √(16*c*tupleMass Y) + √(16*c*tupleMass Y) := by
  apply (HS_sub _ _).trans
  apply add_le_add
  · apply Real.le_sqrt_of_sq_le
    rw [HS_sq]
    exact (logDiff_mass hg.combined hc).trans
      (mul_le_mul_of_nonneg_left (S.combined_mass_le Y) (by positivity))
  exact (S.orthogonal.HS_le S.bounded _).trans (Real.sqrt_le_sqrt (omega_mass hg.block hc))

theorem Actions.right_bound [Nonempty I] [Nonempty A] (h : Actions u Y N W r)
    (hs : RowSupport u.row S.K) :
    HS (S.rightLog Y (act N Y)) ≤ r * (S.factor * √(tupleMass Y+1)) := by
  obtain ⟨M,hm,hb⟩ := hs.lift h.pos.le h.row h.normN
  rw [GainMap.rightLog_act Y hm]
  exact (HS_mul_of_le h.pos.le (labelOp_bound (fun i => op_square (hb i))) _).trans
    (mul_le_mul_of_nonneg_left (defect_bound S.orthogonal S.bounded Y) h.pos.le)

end StrongAdditivity
