import StrongAdditivity.BlochScale

/-! # Homogeneity of the optimized scalar expression -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

theorem envelope_scale_le {r : ℝ} (hr : 0 ≤ r) (D : Data) :
    r * envelope 0 D ≤ envelope 0 (r • D) := by
  obtain ⟨t,ht,he⟩ := optimum_attained (gram D.1) D.2
  have ht' : r*t ∈ Icc 0 (cap (r • D.2)) := by
    rw [cap_scale hr]
    exact ⟨mul_nonneg hr ht.1,mul_le_mul_of_nonneg_left ht.2 hr⟩
  have hb := surplus_le ht' (r • gram D.1)
  rw [surplus_scale hr] at hb
  simp only [envelope,visible_zero,Prod.smul_fst,Prod.smul_snd,gram_scale hr,cells_scale,he]
  linarith only [hb]

theorem envelope_scale {r : ℝ} (hr : 0 < r) (D : Data) :
    envelope 0 (r • D) = r * envelope 0 D := by
  refine le_antisymm ?_ (envelope_scale_le hr.le D)
  have h := envelope_scale_le (inv_pos.mpr hr).le (r • D)
  rw [inv_smul_smul₀ hr.ne'] at h
  rwa [inv_mul_le_iff₀ hr] at h

theorem optimum_zero (a : Rows) : optimum 0 a = 0 := by
  obtain ⟨t,_,h⟩ := optimum_attained 0 a
  simp [h,surplus]

theorem envelope_zero : envelope 0 0 = 0 := by
  have h : gram 0 = 0 := by
    have he := gram_scale (r := 0) le_rfl 0
    simpa only [zero_smul] using he
  rw [envelope,visible_zero,Prod.fst_zero,Prod.snd_zero,h,optimum_zero]
  simp [cells]

end StrongAdditivity.Bloch
