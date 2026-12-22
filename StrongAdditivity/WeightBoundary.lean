import StrongAdditivity.SimplexPeak

/-! # Moving positive weights to the boundary of a face -/

noncomputable section
namespace StrongAdditivity.Columns
open Set Filter Topology

variable {J : Type} [Fintype J]
variable {w : J → ℝ}

omit [Fintype J] in
theorem Full.nn (hw : Full w) : 0 ≤ w := fun i => (hw i).le

theorem Full.near (hw : Full w) : ∀ᶠ v in 𝓝 w, Full v := by
  unfold Full
  rw [eventually_all]
  exact fun i => (continuous_apply i).continuousAt.eventually (Ioi_mem_nhds (hw i))

theorem Full.cut (hw : Full w) {v : J → ℝ} (hv : ∃ i, 0 < v i) :
    ∃ t : ℝ, 0 < t ∧ t • v ≤ w ∧ ∃ i, (w - t • v) i = 0 := by
  classical
  let s := Finset.univ.filter (fun i => 0 < v i)
  have hs (i : J) : i ∈ s ↔ 0 < v i := by simp [s]
  obtain ⟨j,hj⟩ := hv
  obtain ⟨k,hk,hm⟩ := Finset.exists_min_image s (fun i => w i / v i) ⟨j,(hs j).mpr hj⟩
  have hp := (hs k).mp hk
  have ht := div_pos (hw k) hp
  refine ⟨w k/v k,ht,?_,k,?_⟩
  · intro i
    by_cases hi : 0 < v i
    · exact (le_div_iff₀ hi).mp (hm i ((hs i).mpr hi))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le (not_lt.mp hi)).trans (hw i).le
  · change w k - w k / v k * v k = 0
    rw [div_mul_cancel₀ _ hp.ne',sub_self]

theorem Full.split (hw : Full w) {v : J → ℝ} (hv : v ≠ 0) :
    ∃ r : ℝ, 0 ≤ w-r • v ∧ 0 ≤ w+r • v ∧ ∃ i, (w-r • v) i = 0 := by
  let z := fun i => |v i|
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  obtain ⟨t,ht,he,k,hk⟩ := hw.cut (v := z) ⟨j,abs_pos.mpr hj⟩
  have ha : 0 ≤ w-t • v := by
    intro i
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (le_abs_self (v i)) ht.le).trans (he i))
  have hb : 0 ≤ w+t • v := by
    intro i
    have h := (mul_le_mul_of_nonneg_left (neg_le_abs (v i)) ht.le).trans (he i)
    change 0 ≤ w i + t * v i
    rw [mul_neg] at h
    linarith
  change w k - t * |v k| = 0 at hk
  rcases le_total 0 (v k) with h|h
  · rw [abs_of_nonneg h] at hk
    exact ⟨t,ha,hb,k,hk⟩
  · rw [abs_of_nonpos h,mul_neg,sub_neg_eq_add] at hk
    exact ⟨-t,by rwa [neg_smul,sub_neg_eq_add],by rwa [neg_smul,← sub_eq_add_neg],
      k,by rw [neg_smul,sub_neg_eq_add]; exact hk⟩

end StrongAdditivity.Columns
