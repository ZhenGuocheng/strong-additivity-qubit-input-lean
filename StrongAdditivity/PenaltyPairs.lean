import StrongAdditivity.PenaltyTails
import StrongAdditivity.PenaltyFamily
import StrongAdditivity.KernelAverage

/-! # Truncated gain and full penalty at an ordered pair -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {p : ℝ} (m : Matching I) (i : I) (Y : I → CMatrix A)

def mixing (t : ℝ) :=
  mixGain (rowG Y i) (t • rowG Y (m.mate i))

def mixInt (s : Set ℝ) := ∫ t in s, density t * mixing m i Y t

omit [Fintype I] [DecidableEq I] in
theorem mix_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ mixing m i Y t :=
  mixGain_nonneg (rowG_pos _ _) (smul_nonneg ht (rowG_pos _ _))

omit [DecidableEq I] in
theorem mix_bound {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    |mixing m i Y t| ≤ 4*tupleMass Y*√t := by
  rw [abs_of_nonneg (mix_nonneg m i Y ht.1.le)]
  apply (mixGain_le (rowG_pos Y i) (rowG_pos Y (m.mate i)) ht.1 ht.2).trans
  change 2 * √t * (hsSq (Y i) + hsSq (Y (m.mate i))) ≤ _
  linarith only [mul_le_mul_of_nonneg_left (hsSq_le_mass Y i) (Real.sqrt_nonneg t),
    mul_le_mul_of_nonneg_left (hsSq_le_mass Y (m.mate i)) (Real.sqrt_nonneg t)]

omit [DecidableEq I] in
theorem mix_weight {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) :
    IntegrableOn (fun t => density t * mixing m i Y t) (Ioc 0 l) ∧
      |mixInt m i Y (Ioc 0 l)| ≤ 4*tupleMass Y * (∫ t in Ioc 0 l, density t * √t) := by
  refine dominated_root hl hl' ?_ (fun t ht => mix_bound m i Y ht)
  have hc : Continuous (fun t : ℝ => mixGain (rowG Y i)
      (max 0 t • rowG Y (m.mate i))) :=
    continuous_mixGain continuous_const ((continuous_const.max continuous_id).smul continuous_const)
      (fun _ => rowG_pos _ _) (fun _ => smul_nonneg (le_max_left _ _) (rowG_pos _ _))
  apply hc.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [mixing,max_eq_right ht.1.le]

omit [DecidableEq I] in
theorem pair_tail (hp : 0 < p) (hp' : p ≤ 1) :
    0 ≤ mixInt m i Y (Ioc 0 1) - mixInt m i Y (Ioc (cutoff p) 1) ∧
    mixInt m i Y (Ioc 0 1) - mixInt m i Y (Ioc (cutoff p) 1) ≤
      4*tupleMass Y*(64/31*p^62) := by
  have hl := (cutoff_pos hp).le
  have he := cutoff_small hp hp'
  obtain ⟨hi,hb⟩ := mix_weight m i Y hl he
  have ht := (mix_weight m i Y zero_le_one le_rfl).1.mono_set (Ioc_subset_Ioc_left hl)
  have hs : mixInt m i Y (Ioc 0 1) = mixInt m i Y (Ioc 0 (cutoff p)) +
      mixInt m i Y (Ioc (cutoff p) 1) := by
    unfold mixInt
    have hd : Disjoint (Ioc 0 (cutoff p)) (Ioc (cutoff p) 1) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2.not_gt h₂.1
    rw [← setIntegral_union hd measurableSet_Ioc hi ht,
      Ioc_union_Ioc_eq_Ioc hl he]
  rw [hs,add_sub_cancel_right]
  rw [root_mass hp] at hb
  refine ⟨?_,(le_abs_self _).trans hb⟩
  exact setIntegral_nonneg measurableSet_Ioc (fun _ ht => mul_nonneg (density_pos ht.1).le
    (mix_nonneg m i Y ht.1.le))

def ordered (p : ℝ) (S : Segment → GainMap I) : Average I :=
  integrate (volume.restrict (Ioc (cutoff p) 1)) density clip S

theorem ordered_value (hp : 0 < p) :
    value (ordered p (penaltyMap m i)) Y =
      mixInt m i Y (Ioc (cutoff p) 1) + correction p * hsSq (Y (m.mate i)) := by
  have hl := (cutoff_pos hp).le
  have ht := (mix_weight m i Y zero_le_one le_rfl).1.mono_set (Ioc_subset_Ioc_left hl)
  have hh := phi_integrable.mono_set (Ioc_subset_Ioc_left hl)
  unfold value ordered integrate mixInt correction
  rw [← integral_mul_const,← integral_add ht (hh.mul_const _)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t h
  dsimp only
  rw [penalty_value m i Y ⟨hl.trans h.1.le,h.2⟩,mixing]
  ring

end StrongAdditivity.IntegralProbe
