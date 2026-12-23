import StrongAdditivity.LogOrder
import StrongAdditivity.CfcIntertwine

/-! # Logarithmic comparison on a common support -/

noncomputable section
namespace StrongAdditivity.RelativeLog
open QIT Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    {F R P X : CMatrix A} {a b : ℝ}

theorem product_log (hf : F.PosDef) (hr : R.PosDef) (hc : Commute F R) :
    cfc Real.log (F * R) = cfc Real.log F + cfc Real.log R := by
  have h₁ := cfc_intertwines hf.isHermitian hf.isHermitian hc.eq Real.log
  have h₂ := cfc_intertwines hr.isHermitian hr.isHermitian h₁.symm Real.log
  have ht : Commute (CFC.log F) (CFC.log R) := h₂.symm
  have he : NormedSpace.exp (CFC.log F + CFC.log R) = F * R := by
    have hh (x : CMatrix A) : x ∈ Metric.eball 0 (NormedSpace.expSeries ℝ (CMatrix A)).radius :=
      (NormedSpace.expSeries_radius_eq_top ℝ (CMatrix A)).symm ▸ edist_lt_top _ _
    rw [NormedSpace.exp_add_of_commute_of_mem_ball ht (hh _) (hh _),CFC.exp_log _ hf.isStrictlyPositive,
      CFC.exp_log _ hr.isStrictlyPositive]
  have hs (Y : CMatrix A) : IsSelfAdjoint (CFC.log Y) := IsSelfAdjoint.cfc
  change CFC.log (F*R) = CFC.log F + CFC.log R
  rw [← he,CFC.log_exp _ ((hs F).add (hs R))]

theorem product_pos (hf : F.PosDef) (hr : R.PosDef) (hc : Commute F R) :
    (F * R).PosDef := by
  have hp := hc.mul_nonneg hf.posSemidef.nonneg hr.posSemidef.nonneg
  exact (nonneg_iff_posSemidef.mp hp).posDef_iff_isUnit.mpr (hf.isUnit.mul hr.isUnit)

omit [Fintype B] in
theorem supported_log (hx : X.IsHermitian) (hp : P.IsHermitian) (he : P * P = P)
    (hz : P * X = 0) (hr : R.IsHermitian) (hc : Commute P R)
    {Z : Matrix A B ℂ} (hw : P * Z = 0) :
    cfc Real.log (X + P * R) * Z = cfc Real.log X * Z := by
  have hz' : X * P = 0 := by
    simpa only [conjTranspose_mul,hx.eq,hp.eq,conjTranspose_zero] using
      congrArg Matrix.conjTranspose hz
  have ht : (P*R).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_mul,hp.eq,hr.eq,hc.eq]
  have h₁ : (X + P*R) * (1-P) = (1-P) * X := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.add_mul,Matrix.mul_assoc P R P,
      ← hc.eq,← Matrix.mul_assoc,he,hz',zero_add,add_sub_cancel_right,Matrix.sub_mul,
      Matrix.one_mul,hz,sub_zero]
  have h₂ : X * (1-P) = (1-P) * X := by
    rw [Matrix.mul_sub,Matrix.mul_one,hz',Matrix.sub_mul,Matrix.one_mul,hz]
  have hh := (cfc_intertwines (hx.add ht) hx h₁ Real.log).trans
    (cfc_intertwines hx hx h₂ Real.log).symm
  have hh' := congrArg (fun M : CMatrix A => M * Z) hh
  simp only [Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,hw,sub_zero] at hh'
  exact hh'

theorem compare (hp : P.PosSemidef) (he : P*P = P)
    (hu : (F+P).PosDef) (hr : R.PosDef) (hc : Commute F R) (hc' : Commute P R)
    (hx : X.PosSemidef) (hz : P * X = 0)
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 1 ≤ b)
    (hl : a • (F * R) ≤ X) (hh : X ≤ b • (F*R))
    {Z : Matrix A B ℂ} (hw : P * Z = 0) :
    HS (cfc Real.log X * Z - (cfc Real.log (F+P) + cfc Real.log R) * Z) ≤
      (Real.log b - Real.log a) * HS Z := by
  have ht := product_pos hu hr (hc.add_left hc')
  have hn := hc'.mul_nonneg hp.nonneg hr.posSemidef.nonneg
  have hl' : a • ((F+P)*R) ≤ X + P*R := by
    rw [Matrix.add_mul,smul_add]
    exact add_le_add hl ((smul_le_smul_of_nonneg_right ha' hn).trans_eq (one_smul ℝ _))
  have hh' : X + P*R ≤ b • ((F+P)*R) := by
    rw [Matrix.add_mul,smul_add]
    exact add_le_add hh ((one_smul ℝ _).symm.trans_le (smul_le_smul_of_nonneg_right hb hn))
  have hs := (ht.smul ha).isStrictlyPositive.of_le hl'
  have h := HS_log_order ht hs.posDef ha ha' hb hl' hh' Z
  rw [Matrix.sub_mul,supported_log hx.isHermitian hp.isHermitian he hz hr.isHermitian hc' hw,
    product_log hu hr (hc.add_left hc')] at h
  exact h

end StrongAdditivity.RelativeLog
