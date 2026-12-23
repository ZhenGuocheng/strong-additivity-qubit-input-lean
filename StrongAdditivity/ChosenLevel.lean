import StrongAdditivity.RealLevel
import StrongAdditivity.IntegralMaximizers

/-! # The common cutoff for the unrepaired maximum and the intertwining defect -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I A : Type} [Fintype I] [Fintype A] [Nonempty I]

def maxError (Z : I → CMatrix A) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => HS (Z i))

theorem maxError_bounds (Z : I → CMatrix A) :
    0 ≤ maxError Z ∧ maxError Z ≤ √(tupleMass Z) ∧
    √(tupleMass Z) ≤ √(Fintype.card I : ℝ) * maxError Z := by
  have he (i) : HS (Z i) ≤ maxError Z :=
    Finset.le_sup' (fun l => HS (Z l)) (Finset.mem_univ i)
  have hp : 0 ≤ maxError Z := (HS_nonneg _).trans (he (Classical.arbitrary I))
  refine ⟨hp,Finset.sup'_le _ _ (fun i _ => HS_le_mass Z i),?_⟩
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),tupleMass_eq]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => pow_le_pow_left₀ (HS_nonneg _) (he i) 2))

variable {B E : Type} [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {o : Ordering u} {c a : ℝ}
variable (v : w.Probe) (Y : w.Tuples)

def jointError (j : ℕ) :=
  floorError w.scale j + √(tupleMass ((w j).Y - Y j)) + maxError (v.D j - v.T j)

def NearActions (d : Level w.scale) : Prop :=
  ∀ᶠ j in atTop, √(tupleMass (v.D j - v.T j)) ≤ √(Fintype.card I : ℝ) * d.rate j ^ 128

structure CutData (o : Ordering u) (c : ℝ) (d : Level w.scale) : Prop where
  unit : ∀ j, tupleMass (Y j) = 1
  cutoff_eq : ∀ᶠ j in atTop,
    cutoff (d.rate j) = max (jointError v Y j) (c - objective o K C (Y j))
  log_le : ∀ j, |Real.log (cutoff (d.rate j))| ≤ √((w.scale.x j)⁻¹)
  gap : ∀ᶠ j in atTop, c - objective o K C (Y j) ≤ d.rate j ^ 128
  close : ∀ᶠ j in atTop, √(tupleMass ((w j).Y - Y j)) ≤ d.rate j ^ 128
  compatible : NearActions v d

omit [DecidableEq I] in
theorem joint_floor (j : ℕ) : floorError w.scale j ≤ jointError v Y j :=
  (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
    (le_add_of_nonneg_right (maxError_bounds _).1)

omit [DecidableEq I] in
/-- For finite-stage estimates the initial objective gap can have any rapid
decay. At the maximizers in Section S3 the exponential term already covers it. -/
theorem choose_level (h₁ : ∀ j, tupleMass (Y j) = 1)
    (hg : w.scale.Fast (fun j => c - objective o K C (Y j)))
    (hd : w.scale.Fast (fun j => √(tupleMass ((w j).Y - Y j))))
    (he : w.scale.Fast (floorError w.scale)) :
    ∃ d : Level w.scale, CutData v Y o c d := by
  have ht : w.scale.Fast fun j => maxError (v.D j - v.T j) := by
    apply v.error.of_bound
    refine Eventually.of_forall fun j => ?_
    obtain ⟨ha,hb,_⟩ := maxError_bounds (v.D j-v.T j)
    exact (abs_of_nonneg ha).trans_le hb
  have hf : w.scale.Fast (jointError v Y) := (he.add hd).add ht
  let e := fun j => max (jointError v Y j) (c - objective o K C (Y j))
  have hl (j) : floorError w.scale j ≤ e j := (joint_floor v Y j).trans (le_max_left _ _)
  have hr : w.scale.Fast e := by
    intro n
    filter_upwards [hf n,hg n] with j hj hj'
    rw [abs_of_nonneg ((Real.exp_pos _).le.trans (hl j))]
    exact max_le ((le_abs_self _).trans hj) ((le_abs_self _).trans hj')
  obtain ⟨d,hc,hw⟩ := real_level _ hr hl
  have ha : ∀ᶠ j in atTop, jointError v Y j ≤ d.rate j^128 :=
    hc.mono fun j hj => (le_max_left _ _).trans_eq hj.symm
  refine ⟨d,h₁,hc,hw,?_,?_,?_⟩
  · exact hc.mono fun j hj => (le_max_right _ _).trans_eq hj.symm
  · filter_upwards [ha] with j hj
    exact ((le_add_of_nonneg_left (Real.exp_pos _).le).trans
      (le_add_of_nonneg_right (maxError_bounds _).1)).trans hj
  filter_upwards [ha] with j hj
  apply (maxError_bounds _).2.2.trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact (le_add_of_nonneg_left (add_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))).trans hj

omit [DecidableEq I] in
theorem CutData.exact {d : Level w.scale} (h : CutData v Y o c d)
    (h₀ : ∀ j, c - objective o K C (Y j) < floorError w.scale j) :
    ∀ᶠ j in atTop, cutoff (d.rate j) = jointError v Y j :=
  h.cutoff_eq.mono fun j hj => hj.trans (max_eq_left ((h₀ j).le.trans (joint_floor v Y j)))

omit [DecidableEq I] in
theorem Maximizing.exact_level (hm : Maximizing w o c) (v : w.Probe) :
    ∃ (d : Level w.scale) (Y : w.Tuples), CutData v Y o c d := by
  obtain ⟨Z,hz,hg,hd,he⟩ := hm.source
  obtain ⟨d,hc⟩ := choose_level v Z hz hg hd he
  exact ⟨d,Z,hc⟩

end StrongAdditivity.IntegralProbe
