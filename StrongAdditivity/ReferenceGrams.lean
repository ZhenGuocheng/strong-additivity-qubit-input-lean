import StrongAdditivity.SharedColumn
import StrongAdditivity.ActiveGap

/-! # Repeated row and column references restricted to the used labels -/

noncomputable section
namespace StrongAdditivity.RelativeLog
open QIT Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {I B E A : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
    {K : I → Matrix B E ℂ} {N Y Z : I → CMatrix A} {M : B → CMatrix A} {x a : ℝ}
open IntegralProbe
variable {m : Matching I} {d : ℝ}


/-- The repeated reference, extended by zero off the coefficient range. -/
def restricted (K : I → Matrix B E ℂ) (L : B → CMatrix A) :=
  (activePart (total K) ⊗ₖ (1 : CMatrix A)) * labelOp L

omit [Fintype I] [DecidableEq I] [DecidableEq A] in
theorem edge_compare (hx : 0 < x) (hc : ∀ i, x • rowG Y (m.mate i) ≤ rowG Y i) (i : I) :
    (1+x⁻¹)⁻¹ • reference m Y i ≤ rowG Y i ∧ rowG Y i ≤ reference m Y i := by
  have h := smul_le_smul_of_nonneg_left (hc i) (inv_pos.mpr hx).le
  rw [inv_smul_smul₀ hx.ne'] at h
  have he : reference m Y i ≤ (1+x⁻¹) • rowG Y i := by
    rw [add_smul,one_smul]
    exact add_le_add le_rfl h
  refine ⟨(smul_le_smul_of_nonneg_left he (by positivity : 0 ≤ (1+x⁻¹)⁻¹)).trans_eq
    (inv_smul_smul₀ (by positivity : 1+x⁻¹ ≠ 0) _),reference_lower i⟩

omit [DecidableEq I] [DecidableEq E] in
theorem coefficient_ceiling (h : ∀ i, hsSq (K i) ≤ 1) :
    total K ≤ (Fintype.card I : ℝ) • activePart (total K) := by
  have hx := (nonneg_iff_posSemidef.mp (total_nonneg K)).isHermitian
  have hu : total K ≤ (Fintype.card I : ℝ) • (1 : CMatrix B) := by
    unfold total
    have H := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      (gram_trace_bound (K i)).trans ((smul_le_smul_of_nonneg_right (h i)
        (zero_le_one : (0 : CMatrix B) ≤ 1)).trans_eq (one_smul ℝ _))
    simpa only [Finset.sum_const, Finset.card_univ,Nat.cast_smul_eq_nsmul] using H
  have ht := conj_mono' hu (activePart (total K))
  rwa [active_herm hx,active_mul_self hx,self_mul_active hx,Matrix.mul_smul,
    Matrix.mul_one,Matrix.smul_mul,active_idem hx] at ht

theorem commute_order {U V D : CMatrix B} (hd : D.PosDef)
    (hu : Commute U D) (hv : Commute V D) (h : U ≤ V) : U * D ≤ V * D := by
  have hc : Commute (V-U) D := hv.sub_left hu
  simpa only [Matrix.sub_mul,sub_nonneg] using
    hc.mul_nonneg (sub_nonneg.mpr h) hd.posSemidef.nonneg

theorem range_commute {D : CMatrix (B × A)} {F : CMatrix B} (hf : F.PosSemidef)
    (ht : Commute (F ⊗ₖ (1 : CMatrix A)) D) :
    Commute (patch F ⊗ₖ (1 : CMatrix A)) D ∧
    Commute (activePart F ⊗ₖ (1 : CMatrix A)) D := by
  have hq := (hf.kronecker (Matrix.PosDef.one : (1 : CMatrix A).PosDef).posSemidef).isHermitian
  have he := cfc_intertwines hq hq ht.eq nullWeight
  rw [repeated A hf.isHermitian] at he
  have hp : Commute (patch F ⊗ₖ (1 : CMatrix A)) D := he
  refine ⟨hp,?_⟩
  have hi : activePart F ⊗ₖ (1:CMatrix A) + patch F ⊗ₖ (1:CMatrix A) = 1 := by
    change (1 - patch F) ⊗ₖ _ + _ = _
    rw [← Matrix.add_kronecker,sub_add_cancel,Matrix.one_kronecker_one]
  rw [eq_sub_of_add_eq hi]
  exact (Commute.one_left D).sub_left hp

omit [DecidableEq I] [DecidableEq E] in
theorem reference_bounds {L : B → CMatrix A} (hl : Respects K (reference m Y) L)
    (hd : ∀ b, (L b).PosDef) (hy : ∀ i, (rowG Y i).PosDef)
    (hk : ∀ i, hsSq (K i) ≤ 1) (hd' : d • activePart (total K) ≤ total K) :
    d • restricted K L ≤ gramSum K (reference m Y) ∧
    gramSum K (reference m Y) ≤ (Fintype.card I : ℝ) • restricted K L := by
  have ht := respects_commute hl (reference_positive hy) hd
  have hu := (range_commute (nonneg_iff_posSemidef.mp (total_nonneg K)) ht).2
  have hj : (0:CMatrix A) ≤ 1 := zero_le_one
  have hp := tensor_mono_right hj hd'
  have hq := tensor_mono_right hj (coefficient_ceiling hk)
  rw [Matrix.smul_kronecker] at hp hq
  have hlo := commute_order (labels_definite hd) (hu.smul_left d) ht hp
  have hhi := commute_order (labels_definite hd) ht (hu.smul_left (Fintype.card I : ℝ)) hq
  rw [Matrix.smul_mul,ht.eq,respects_total hl] at hlo hhi
  exact ⟨hlo,hhi⟩

end StrongAdditivity.RelativeLog
