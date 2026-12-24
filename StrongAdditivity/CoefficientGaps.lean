import StrongAdditivity.CoefficientFloors
import StrongAdditivity.LabelInverses
import StrongAdditivity.RegularComponent
import StrongAdditivity.ActiveGap
import StrongAdditivity.LabelGram
import StrongAdditivity.SpectralCut
import StrongAdditivity.ThinFactor

/-! # Uniform coefficient gaps for the two probe orientations and the signed pairs -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix RelativeLog
open scoped ComplexOrder MatrixOrder
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {K : I → Matrix B E ℂ} {a d : ℝ}

def BothGaps (K : I → Matrix B E ℂ) (d : ℝ) :=
  d • activePart (RelativeLog.total K) ≤ RelativeLog.total K ∧
    d • activePart (RelativeLog.total (adjBlocks K)) ≤ RelativeLog.total (adjBlocks K)

theorem BothGaps.flip (h : BothGaps K d) : BothGaps (adjBlocks K) d := by
  unfold BothGaps
  rw [adjBlocks_adj]
  exact h.symm

theorem BothGaps.weaken (h : BothGaps K d) (ha : a ≤ d) : BothGaps K a :=
  ⟨(smul_le_smul_of_nonneg_right ha
    (active_le (nonneg_iff_posSemidef.mp (total_nonneg K)).isHermitian).1).trans h.1,
   (smul_le_smul_of_nonneg_right ha
    (active_le (nonneg_iff_posSemidef.mp (total_nonneg (adjBlocks K))).isHermitian).1).trans h.2⟩

theorem fixed_gaps (K : I → Matrix B E ℂ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ BothGaps K d := by
  obtain ⟨b,hb,hb',h₁,_⟩ := active_gap (total_nonneg K)
  obtain ⟨c,hc,_,h₂,_⟩ := active_gap (total_nonneg (adjBlocks K))
  exact ⟨min b c,lt_min hb hc,(min_le_left _ _).trans hb',
    (smul_le_smul_of_nonneg_right (min_le_left _ _)
      (active_le (nonneg_iff_posSemidef.mp (total_nonneg K)).isHermitian).1).trans h₁,
    (smul_le_smul_of_nonneg_right (min_le_right _ _)
      (active_le (nonneg_iff_posSemidef.mp (total_nonneg (adjBlocks K))).isHermitian).1).trans h₂⟩

theorem reverse_square {T : CMatrix Bool} (ha : 0 < a)
    (ht : a • (1 : CMatrix Bool) ≤ Tᴴ * T) : a • (1 : CMatrix Bool) ≤ T * Tᴴ := by
  obtain ⟨hu,h⟩ := label_inverse ha ht
  have hi := Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hh := conj_mono' h T
  rw [← Matrix.mul_assoc,hi,Matrix.one_mul,← Matrix.conjTranspose_mul,hi,
    Matrix.conjTranspose_one,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at hh
  exact (smul_le_smul_of_nonneg_left hh ha.le).trans_eq (smul_inv_smul₀ ha.ne' _)

omit [DecidableEq E] in
theorem sum_floor [Nonempty I] (ha : 0 < a)
    (h : a • (1 : CMatrix B) ≤ (∑ i, K i) * (∑ i, K i)ᴴ) :
    (a / Fintype.card I) • activePart (RelativeLog.total K) ≤ RelativeLog.total K := by
  have hn : 0 < (Fintype.card I : ℝ) := by positivity
  have hp := (active_le (nonneg_iff_posSemidef.mp (total_nonneg K)).isHermitian).2
  have hh := (smul_le_smul_of_nonneg_left hp ha.le).trans (h.trans (gram_of_sum K))
  have he := smul_le_smul_of_nonneg_left hh (inv_pos.mpr hn).le
  rwa [inv_smul_smul₀ hn.ne',smul_smul,← div_eq_inv_mul] at he

theorem sum_gaps [Nonempty I] {K : I → CMatrix Bool} (ha : 0 < a)
    (h : a • (1 : CMatrix Bool) ≤ (∑ i, K i)ᴴ * (∑ i, K i)) :
    BothGaps K (a / Fintype.card I) := by
  refine ⟨sum_floor ha (reverse_square ha h),sum_floor ha ?_⟩
  simp only [adjBlocks,← Matrix.conjTranspose_sum,conjTranspose_conjTranspose]
  exact h

variable [DecidableEq I] [Nonempty I] {l u v : ℝ}

theorem slot_floor {T : CMatrix Bool} (hl : 0 < l)
    (ht : l • (1:CMatrix Bool) ≤ Tᴴ * T) (hd : 0 < d)
    (hu : d ≤ (u/2)^2) (hv : d ≤ (v/2)^2) (i k : I) :
    BothGaps (slots i k (T * spot false u) (T * spot true v))
      (l*d / Fintype.card I) := by
  let w := fun b : Bool => if b then v/2 else u/2
  have he : spot false u + spot true v = realDiag w := by
    ext b c
    cases b <;> cases c <;> simp [spot,realDiag,w]
  have hw : d • (1:CMatrix Bool) ≤ (realDiag w)ᴴ * realDiag w := by
    rw [realDiag_adjoint,realDiag_mul,← realDiag_one Bool,realDiag_smul]
    apply realDiag_mono
    intro b
    cases b
    · simpa [w,sq] using hu
    · simpa [w,sq] using hv
  have hs : (∑ j, slots i k (T * spot false u) (T * spot true v) j) =
      T * realDiag w := by
    simp only [slots,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      ← Matrix.mul_add,he]
  apply sum_gaps (mul_pos hl hd)
  rw [hs,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Tᴴ,← smul_smul]
  have hm := conj_mono ht (realDiag w)
  rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_assoc] at hm
  exact (smul_le_smul_of_nonneg_left hw hl.le).trans hm

def pairGap (I : Type) [Fintype I] : ℝ := (1/8)/(Fintype.card I : ℝ)

theorem pairGap_bounds (I : Type) [Fintype I] [Nonempty I] :
    0 < pairGap I ∧ pairGap I ≤ 1 := by
  have hn : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  unfold pairGap
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem probe_gaps (hl : 0 < l) (hl' : l ≤ 1/2) {i k : I} (h : i ≠ k) (c r : ℝ) :
    BothGaps (rowMap h (coordinates (c,r))).K (pairGap I*l^2*Real.exp (-|c|)) ∧
    BothGaps (colMap h (coordinates (c,r))).K (pairGap I*l^2*Real.exp (-|c|)) := by
  let z := coordinates (c,r)
  let d := l*Real.exp (-|c|)/8
  have h₀ (b : Bool) : d ≤ (amp z b / 2)^2 := by
    unfold d z
    linarith only [amplitude_floor c r b,mul_le_of_le_one_left
      (Real.exp_pos (-|c|)).le (show l ≤ 1 by linarith)]
  have hg (T : CMatrix Bool) (ht : l • (1 : CMatrix Bool) ≤ Tᴴ * T) :=
    slot_floor hl ht (by unfold d; positivity : 0 < d) (h₀ false) (h₀ true) i k
  rw [show pairGap I*l^2*Real.exp (-|c|) = l*d / Fintype.card I by unfold pairGap d; ring]
  refine ⟨hg (shear z) ((smul_le_smul_of_nonneg_right hl' zero_le_one).trans
    (shear_bounds z).1),?_⟩
  have hh := (hg (root z)ᴴ (by rw [conjTranspose_conjTranspose,root_gram]; exact correlation_lower z hl')).flip
  simp only [adj_slots,conjTranspose_mul,spot_herm,conjTranspose_conjTranspose] at hh
  exact hh

theorem sign_gaps {l t : Segment} (hl : 0 < l.val) (hl' : l.val ≤ 1/2)
    (ht : l.val ≤ t.val) (m : Matching I) (i : I) :
    BothGaps (signMap l m i t).K (pairGap I*l.val^2*Real.exp (-|(0:ℝ)|)) ∧
    BothGaps (signAdj l m i t).K (pairGap I*l.val^2*Real.exp (-|(0:ℝ)|)) := by
  have hh : l.val • (1:CMatrix Bool) ≤ (signFactor l)ᴴ * signFactor l := by
    rw [sign_factor l.property]
    exact (smul_le_smul_of_nonneg_right (show l.val ≤ 2*l.val by linarith)
      zero_le_one).trans (sign_gram_bounds hl').1
  have h₂ : l.val/8 ≤ (2*√t.val/2)^2 := by
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.sq_sqrt t.property.1]
    linarith
  have h := slot_floor hl hh (by positivity : 0 < l.val/8)
    (by norm_num; linarith : l.val/8 ≤ ((2:ℝ)/2)^2) h₂ i (m.mate i)
  rw [abs_zero,neg_zero,Real.exp_zero,mul_one,
    show pairGap I*l.val^2 = l.val*(l.val/8)/Fintype.card I by unfold pairGap; ring]
  exact ⟨h,h.flip⟩

end StrongAdditivity.IntegralProbe
