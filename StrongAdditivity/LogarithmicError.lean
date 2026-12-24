import StrongAdditivity.SignScore
import StrongAdditivity.PaperEntropy

/-! # Separate logarithmic truncation and binary sign errors in the smoothed score -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix Set MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

def omitted (p : ℝ) := (2 + |Real.log (cutoff p)|) * p^126
def binaryLoss (l : ℝ) := -phi (1-l)-phi l
def signError (p : ℝ) := (p^2)⁻¹ * binaryLoss (cutoff p)

theorem binaryLoss_nonneg {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) : 0 ≤ binaryLoss l := by
  have hn (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : phi x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hx (Real.log_nonpos hx hx')
  unfold binaryLoss
  linarith [hn _ hl hl',hn (1-l) (by linarith) (by linarith)]

theorem log_scale_gap {t l : ℝ} (ht : 0 < t) (ht' : t ≤ l) (hl : l ≤ 1) :
    t*(1+|Real.log t|) ≤ (2+|Real.log l|)*√l*√t := by
  have hp := ht.trans_le ht'
  have hh := log_gap_sqrt ht hp ht'
  have hm : (Real.log l - Real.log t) * √t ≤ √l := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hp)
    linarith only [hh,ht,Real.mul_self_sqrt hp.le]
  have hu := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht')
    (by linarith [Real.log_nonpos hp.le hl] : 0 ≤ 1-Real.log l)
  have h : (1-Real.log t)*√t ≤ (2-Real.log l)*√l := by linarith
  rw [abs_of_nonpos (Real.log_nonpos ht.le (ht'.trans hl)),
    abs_of_nonpos (Real.log_nonpos hp.le hl),← sub_eq_add_neg,← sub_eq_add_neg]
  apply le_trans _ (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))
  rw [mul_assoc,Real.mul_self_sqrt ht.le,mul_comm t]

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {p : ℝ} (m : Matching I) (i : I) (Y : I → CMatrix A)

omit [DecidableEq I] in
theorem log_tail_point {t l : ℝ} (ht : 0 < t) (ht' : t ≤ l) (hl : l ≤ 1) :
    mixing m i Y t ≤ (2*tupleMass Y*((2+|Real.log l|)*√l))*√t := by
  have h := (le_abs_self _).trans (Paper.tail_from_mix (rowG_pos Y i)
    (rowG_pos Y (m.mate i)) ht (ht'.trans hl))
  have hs : hsSq (Y i) + hsSq (Y (m.mate i)) ≤ 2*tupleMass Y := by
    linarith only [hsSq_le_mass Y i,hsSq_le_mass Y (m.mate i)]
  exact h.trans ((mul_le_mul (log_scale_gap ht ht' hl) hs
    (add_nonneg (hsSq_nonneg _) (hsSq_nonneg _)) (by positivity)).trans_eq (by ring))

omit [DecidableEq I] in
theorem pair_tail_log (hp : 0 < p) (hp' : p ≤ 1) :
    0 ≤ mixInt m i Y (Ioc 0 1) - mixInt m i Y (Ioc (cutoff p) 1) ∧
    mixInt m i Y (Ioc 0 1) - mixInt m i Y (Ioc (cutoff p) 1) ≤
      2*tupleMass Y*(64/31*omitted p) := by
  have hl := (cutoff_pos hp).le
  have he := cutoff_small hp hp'
  have hi := (mix_weight m i Y hl he).1
  have ht := (mix_weight m i Y zero_le_one le_rfl).1.mono_set (Ioc_subset_Ioc_left hl)
  have hs : mixInt m i Y (Ioc 0 1) = mixInt m i Y (Ioc 0 (cutoff p)) +
      mixInt m i Y (Ioc (cutoff p) 1) := by
    unfold mixInt
    have hd : Disjoint (Ioc 0 (cutoff p)) (Ioc (cutoff p) 1) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2.not_gt h₂.1
    rw [← setIntegral_union hd measurableSet_Ioc hi ht,
      Ioc_union_Ioc_eq_Ioc hl he]
  rw [hs,add_sub_cancel_right]
  refine ⟨setIntegral_nonneg measurableSet_Ioc (fun _ ht => mul_nonneg (density_pos ht.1).le
    (mix_nonneg m i Y ht.1.le)),?_⟩
  have heq : 2*tupleMass Y*(64/31*omitted p) =
      2*tupleMass Y*((2+|Real.log (cutoff p)|)*√(cutoff p)) * (64/31 * p^62) := by
    have hv : √(cutoff p) = p^64 := by
      rw [Real.sqrt_eq_iff_mul_self_eq hl (by positivity),cutoff,← pow_add]
    rw [hv,omitted]
    ring
  rw [heq,← root_mass hp,← integral_const_mul]
  apply setIntegral_mono_on hi ((root_integrable hl).const_mul _) measurableSet_Ioc
  intro t ht
  rw [mul_left_comm (2*tupleMass Y*((2+|Real.log (cutoff p)|)*√(cutoff p)))]
  exact mul_le_mul_of_nonneg_left (log_tail_point m i Y ht.1 ht.2 he) (density_pos ht.1).le

variable (u : Regulation I)

omit [DecidableEq I] in
theorem side_tail_log (m : Matching I) (hp : 0 < p) (hp' : p ≤ 1) :
    0 ≤ side m Y (Ioc 0 1) - side m Y (Ioc (cutoff p) 1) ∧
    side m Y (Ioc 0 1) - side m Y (Ioc (cutoff p) 1) ≤
      Fintype.card I * (2*tupleMass Y*(64/31*omitted p)) := by
  rw [side,side,← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg fun i _ => (pair_tail_log m i Y hp hp').1,?_⟩
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => (pair_tail_log m i Y hp hp').2)

omit [DecidableEq I] in
theorem penalty_tail_log (hp : 0 < p) (hp' : p ≤ 1) :
    0 ≤ penalty u Y (Ioc 0 1) - penalty u Y (Ioc (cutoff p) 1) ∧
    penalty u Y (Ioc 0 1) - penalty u Y (Ioc (cutoff p) 1) ≤
      Fintype.card I * (4*tupleMass Y*(64/31*omitted p)) := by
  obtain ⟨h₁,h₂⟩ := side_tail_log Y u.row hp hp'
  obtain ⟨h₃,h₄⟩ := side_tail_log (adjBlocks Y) u.col hp hp'
  rw [tupleMass_adj] at h₄
  unfold penalty
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

section
variable (t l : Segment)

theorem sign_binary (hl : 0 < l.val) :
    0 ≤ (penaltyMap m i t).value Y - (signMap l m i t).value Y ∧
    (penaltyMap m i t).value Y - (signMap l m i t).value Y ≤
      binaryLoss l * tupleMass Y := by
  let X := scaledPair (Y i) (Y (m.mate i)) t
  let V := signedBlock 0 X
  have hp := (posSemidef_conjTranspose_mul_self V).nonneg
  have ht : (Vᴴ*V).trace.re ≤ tupleMass Y := by
    have he := (signMap origin m i t).combined_mass_le Y
    change hsSq (combine (signCoeffs m i t 0) Y) ≤ _ at he
    rw [show (0:ℝ) = origin.val from rfl,sign_form m i Y t origin] at he
    rw [Matrix.trace_mul_comm]
    exact he
  have hn := (nonneg_iff_posSemidef.mp hp).trace_nonneg.1
  rw [← sign_origin,sign_gain,sign_gain,sub_sub_sub_cancel_right,signed_mixture l.property]
  obtain ⟨h₁,h₂⟩ := sign_entropy hp hl.le l.property.2
  exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_left ht (binaryLoss_nonneg hl.le l.property.2))⟩

theorem ordered_binary (hp : 0 < p) (hp' : p ≤ 1) :
    0 ≤ value (ordered p (penaltyMap m i)) Y -
      value (ordered p (signMap (smoothLevel p) m i)) Y ∧
    value (ordered p (penaltyMap m i)) Y -
      value (ordered p (signMap (smoothLevel p) m i)) Y ≤ 64 * tupleMass Y * signError p := by
  let r := smoothLevel p
  have hl : 0 < r.val := (level_eq hp hp').symm ▸ cutoff_pos hp
  have h := density_integrable hp hp'
  have hi := value_integrable (joint_penalty m i) h continuous_clip Y
  have hj := value_integrable (joint_sign r m i) h continuous_clip Y
  unfold value ordered integrate
  rw [← integral_sub hi hj]
  constructor
  · refine setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
    rw [← mul_sub]
    exact mul_nonneg (density_pos ((cutoff_pos hp).trans ht.1)).le
      (sign_binary m i Y (clip t) r hl).1
  apply le_trans (b := ∫ t in Ioc (cutoff p) 1, density t * (binaryLoss r*tupleMass Y))
  · apply setIntegral_mono_on (hi.sub hj) (h.mul_const _) measurableSet_Ioc
    intro t ht
    change density t * _ - density t * _ ≤ _
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (sign_binary m i Y (clip t) r hl).2
      (density_pos ((cutoff_pos hp).trans ht.1)).le
  rw [integral_mul_const,density_mass hp hp',show r.val = cutoff p from level_eq hp hp',signError]
  have he := mul_nonneg (binaryLoss_nonneg (cutoff_pos hp).le (cutoff_small hp hp'))
    (tupleMass_nonneg Y)
  linarith only [he]

end

section

theorem ordered_sum_binary (m : Matching I) (hp : 0 < p) (hp' : p ≤ 1) :
    0 ≤ (∑ i, value (ordered p (penaltyMap m i)) Y) -
      ∑ i, value (ordered p (signMap (smoothLevel p) m i)) Y ∧
    (∑ i, value (ordered p (penaltyMap m i)) Y) -
      (∑ i, value (ordered p (signMap (smoothLevel p) m i)) Y) ≤
      Fintype.card I * (64 * tupleMass Y * signError p) := by
  rw [← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg fun i _ => (ordered_binary m i Y hp hp').1,?_⟩
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => (ordered_binary m i Y hp hp').2)

theorem sign_total_binary (hp : 0 < p) (hp' : p ≤ 1) :
    0 ≤ value (penaltyAverage u p) Y - value (signAverage u p) Y ∧
    value (penaltyAverage u p) Y - value (signAverage u p) Y ≤
      Fintype.card I * (128 * tupleMass Y * signError p) := by
  obtain ⟨h₁,h₂⟩ := ordered_sum_binary Y u.row hp hp'
  obtain ⟨h₃,h₄⟩ := ordered_sum_binary (adjBlocks Y) u.col hp hp'
  rw [tupleMass_adj] at h₄
  have he (i : I) : value (ordered p (penaltyAdj u.col i)) Y =
      value (ordered p (penaltyMap u.col i)) (adjBlocks Y) := by
    simp only [value,ordered,integrate,penalty_adj_value]
  have hf (i : I) : value (ordered p (signAdj (smoothLevel p) u.col i)) Y =
      value (ordered p (signMap (smoothLevel p) u.col i)) (adjBlocks Y) := by
    simp only [value,ordered,integrate,signAdj,GainMap.value_adj]
  have hg : value (penaltyAverage u p) Y - value (signAverage u p) Y =
      ((∑ i, value (ordered p (penaltyMap u.row i)) Y) +
        (∑ i, value (ordered p (penaltyAdj u.col i)) Y)) -
      ((∑ i, value (ordered p (signMap (smoothLevel p) u.row i)) Y) +
        (∑ i, value (ordered p (signAdj (smoothLevel p) u.col i)) Y)) := rfl
  simp only [hg,he,hf]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

section
variable {u} {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (o : Ordering u) {K : I → Matrix B E ℂ} {C : CMatrix I} {c : ℝ}
    (hk : OrthogonalMap K (fun _ => 1))

theorem smooth_split_error (hp : 0 < p) (hp' : p ≤ 1) :
    let err := (blockCost (adjustedCost o C c p) Y).re - value (smoothed o hk p) Y -
      (c * tupleMass Y - objective o K C Y)
    0 ≤ err ∧ err ≤ u.ε * Fintype.card I * tupleMass Y *
      (4*(64/31)*omitted p + 128*signError p) := by
  have hd : value (average o hk p) Y - value (smoothed o hk p) Y =
      u.ε * (value (penaltyAverage u p) Y - value (signAverage u p) Y) := by
    simp only [value,average,smoothed]
    ring
  have hs := split (C := C) (c := c) o hk hp Y
  obtain ⟨ht,hn⟩ := penalty_tail_log Y u hp hp'
  obtain ⟨hh,hb⟩ := sign_total_binary Y u hp hp'
  dsimp only
  constructor
  · linarith only [hs,hd,mul_nonneg u.pos.le ht,mul_nonneg u.pos.le hh]
  linarith only [hs,hd,mul_le_mul_of_nonneg_left hn u.pos.le,mul_le_mul_of_nonneg_left hb u.pos.le]

/-- With ℓ = p^128 and α = 1/64 the two errors give a common multiple
of ℓ^(7/8), uniformly on every fixed ball. -/
theorem smooth_seven_eighths (hp : 0 < p) (hp' : p ≤ 1) :
    let err := (blockCost (adjustedCost o C c p) Y).re - value (smoothed o hk p) Y -
      (c * tupleMass Y - objective o K C Y)
    0 ≤ err ∧ err ≤ u.ε * Fintype.card I * tupleMass Y * 2400 * (cutoff p)^(7/8 : ℝ) := by
  have hl := cutoff_pos hp
  have hl' := cutoff_small hp hp'
  have h₁ : omitted p ≤ 18 * p^118 := by
    have h := log_tail hl
    have hh := le_fine hl hl'
    rw [fine_cutoff hp] at hh h
    have h₂ : (2 + |Real.log (cutoff p)|) * cutoff p ≤ 18*p^120 := by
      rw [abs_of_nonpos (Real.log_nonpos hl.le hl')]
      linarith
    apply le_of_mul_le_mul_right _ (by positivity : 0 < p^2)
    rw [omitted,mul_assoc,← pow_add,mul_assoc (18:ℝ),← pow_add]
    exact h₂
  have h₂ : signError p ≤ 17 * p^118 := by
    have h := binary_fine hl hl'
    rw [fine_cutoff hp] at h
    rw [signError,← div_eq_inv_mul,div_le_iff₀ (by positivity)]
    exact h.trans_eq (by ring)
  have h₃ : 4*(64/31)*omitted p + 128*signError p ≤ 2400 * p^112 := by
    linarith only [h₁,h₂,pow_le_pow_of_le_one hp.le hp' (by decide : 112 ≤ 118),
      show 0 ≤ p^112 by positivity]
  obtain ⟨hn,hu⟩ := smooth_split_error (C := C) (c := c) Y o hk hp hp'
  refine ⟨hn,hu.trans ?_⟩
  rw [cutoff,← Real.rpow_natCast_mul hp.le,show (128:ℕ) * (7/8 : ℝ) = ((112:ℕ):ℝ) by norm_num,
    Real.rpow_natCast,mul_assoc _ (2400:ℝ)]
  exact mul_le_mul_of_nonneg_left h₃ (mul_nonneg
    (mul_nonneg u.pos.le (Nat.cast_nonneg _)) (tupleMass_nonneg Y))

end
end

end StrongAdditivity.IntegralProbe
