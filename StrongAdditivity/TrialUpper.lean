import StrongAdditivity.ProbeTrial

/-! # The upper bound for a finite-difference test at a near-maximizer -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {F : Average I} {C : CMatrix I} {p b : ℝ}

def Dominated (F : Average I) (C : CMatrix I) : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] (Y : I → CMatrix D),
    value F Y ≤ (blockCost C Y).re

theorem budget (hp : 0 < p) (hp' : p ≤ 1) {t g : ℝ} (ht : |t| ≤ window p)
    (hb : 0 ≤ b) (hg : g ≤ b*p^62) : (1+Real.exp t) * g / (p^24)^2 ≤ 2*b*p^8 := by
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left hg (by positivity)).trans
  apply (mul_le_mul_of_nonneg_right (window_budget hp hp' ht) (by positivity :
    0 ≤ b*p^62)).trans_eq
  field_simp

variable (T : Trial I A)

theorem Trial.area_bound (hd : Dominated F C) (hf : Exact F) (hp : 0 < p) (hp' : p ≤ 1)
    (hb : 0 ≤ b) (hr : T.R = window p) (hh : T.h = p^24)
    (hg : (blockCost C T.Y).re - value F T.Y ≤ b*p^62) :
    (∫ t in (-T.R)..T.R, T.flux F t) ≤
      2*T.R * ((blockCost C T.D).re + 2*b*p^8) := by
  have hw := hr.symm ▸ window_nonneg hp hp'
  let c := (blockCost C T.D).re + 2*b*p^8
  have he : (∫ _ : ℝ in (-T.R)..T.R, c) = 2*T.R*c := by
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_neg_eq_add,two_mul]
  rw [← he]
  apply intervalIntegral.integral_mono_on (by linarith) (hf T hw).1 intervalIntegrable_const
  intro t ht
  have ht' : |t| ≤ window p := by rw [← hr]; exact abs_le.mpr ht
  have hc := hd (trialTuple T.Y T.D (copyScale t) T.h)
  rw [cost_trial,copyScale_sq,hh] at hc
  have ha := budget hp hp' ht' hb hg
  rw [div_le_iff₀ (by positivity)] at ha
  rw [flux,hh,div_le_iff₀ (by positivity)]
  unfold c
  linarith only [ha,hc]

theorem Trial.line_bound (hd : Dominated F C) (hc : C.IsHermitian) (hp : 0 < p)
    (hh : T.k = p^24) (hg : (blockCost C T.Y).re - value F T.Y ≤ b*p^62) :
    (value F (stepBlocks T.Y T.Z T.k) - value F T.Y) / T.k ≤
      2*costPair C T.Y T.Z + b*p^38 + p^24 * (blockCost C T.Z).re := by
  have hs := hd (stepBlocks T.Y T.Z T.k)
  rw [stepBlocks,blockCost_step hc,hh] at hs
  rw [stepBlocks,hh,div_le_iff₀ (by positivity)]
  linarith only [hg,hs]

theorem Trial.upper (hd : Dominated F C) (hf : Exact F) (hc : C.IsHermitian)
    (hp : 0 < p) (hp' : p ≤ 1) (hb : 0 ≤ b) (hr : T.R = window p) (hh : T.h = p^24)
    (hk : T.k = p^24) (hg : (blockCost C T.Y).re - value F T.Y ≤ b*p^62) :
    F T.test ≤ T.slack * mass F + 8*b*T.R*p^8 + b*p^38 + p^24 * (blockCost C T.Z).re +
      (4*T.R*(blockCost C T.D).re + 2*costPair C T.Y T.Z) := by
  rw [(hf T (hr.symm ▸ window_nonneg hp hp')).2,result]
  linarith only [T.area_bound hd hf hp hp' hb hr hh hg, T.line_bound hd hc hp hk hg]

end StrongAdditivity.IntegralProbe
