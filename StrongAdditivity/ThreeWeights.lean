import StrongAdditivity.OpenQubit
import StrongAdditivity.KappaFiber
import StrongAdditivity.BlochScale

/-! # Cutting a positive three-column table at fixed logarithmic off-diagonal -/

noncomputable section
namespace StrongAdditivity.Columns
open Set Filter Topology

open Bloch

theorem reg_scale {A : Q} (h : Reg A) {r : ℝ} (hr : 0 < r) : Reg (r • A) := by
  refine ⟨mul_pos hr h.1,?_⟩
  rw [rad_scale hr.le]
  exact mul_lt_mul_of_pos_left h.2 hr

theorem kappa_scale {A : Q} (h : Reg A) {r : ℝ} (hr : 0 < r) :
    kappa (r • A) = kappa A := by
  have hu : hi (r • A) = r * hi A := by
    rw [hi,rad_scale hr.le,hi,show massQ (r • A) = r * massQ A from rfl]
    ring
  have hl : lo (r • A) = r * lo A := by
    rw [lo,rad_scale hr.le,lo,show massQ (r • A) = r * massQ A from rfl]
    ring
  rw [kappa_eq,kappa_eq A,hu,hl,Real.log_mul hr.ne' h.upper.ne',
    Real.log_mul hr.ne' h.pos.ne',rad_scale hr.le,show off (r • A) = r * off A from rfl,
    mul_div_mul_left _ _ hr.ne']
  ring

variable {J : Type} [Fintype J]

theorem cut_level {w : J → ℝ} (hw : Full w) (L : (J → ℝ) ≃ₗ[ℝ] Q)
    (hcone : ∀ v, 0 ≤ v → cone (L v) ∧ 0 ≤ off (L v)) :
    ∃ u : J → ℝ, Full u ∧ u ≤ w ∧ u ≠ w ∧ (∃ i, (w-u) i = 0) ∧
      Reg (L u) ∧ kappa (L w) = kappa (L u) := by
  have hN := positive_image hw L
  have hr : Reg (L w) := by
    apply interior_reg
    filter_upwards [hN] with B hB
    simpa only [L.apply_symm_apply] using hcone (L.symm B) hB.nn
  obtain ⟨B,⟨hB,hb⟩,hm,hn,hk⟩ := log_level hr ((reg_near hr).and hN)
  have he : ∃ i, 0 < (L.symm B) i := by
    by_contra! hx
    have hz : L.symm B = 0 := le_antisymm hx hb.nn
    have hz' : B = 0 := L.symm.injective (by rw [hz,map_zero])
    rw [hz'] at hB
    exact lt_irrefl 0 hB.1
  obtain ⟨r,hr',hu,h0⟩ := hw.cut he
  refine ⟨r • L.symm B,fun i => mul_pos hr' (hb i),hu,?_,h0,?_,?_⟩
  · intro e
    have h : r • B = L w := by simpa only [map_smul,L.apply_symm_apply] using congrArg L e
    have h1 : r * massQ B = massQ (L w) := congrArg massQ h
    rw [hm] at h1
    have h2 : r = 1 := mul_right_cancel₀ hr.mass.ne' (h1.trans (one_mul _).symm)
    rw [h2,one_smul] at h
    exact hn h
  · rw [map_smul,L.apply_symm_apply]
    exact reg_scale hB hr'
  · rw [map_smul,L.apply_symm_apply,kappa_scale hB hr',hk]

end StrongAdditivity.Columns
