import StrongAdditivity.KappaBounds
import StrongAdditivity.GapCalculus

/-! # Existence of a stationary auxiliary matrix for positive data -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

open Filter Topology

variable {R : Q} {a : Rows} {t : ℝ}

theorem sum_reg (hr : Reg R) (ha : good a) (ht : t ∈ Icc 0 (cap a)) :
    Reg (aux a t + R) := by
  rw [add_comm]
  exact hr.add (aux_cone ha.nn ht) ht.1

theorem sum_cont (hr : Reg R) (ha : good a) (ht : t ∈ Icc 0 (cap a)) :
    ContinuousAt (fun y => kappa (aux a y + R)) t := by
  have hc : Continuous (aux a) := by unfold aux; fun_prop
  have he : ContinuousAt (fun y => aux a y + R) t := (hc.add continuous_const).continuousAt
  exact (sum_reg hr ha ht).kappa_cont.comp (f := fun y => aux a y + R) he

theorem gap_positive (hr : Reg R) (ha : good a) :
    ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < gap R a y := by
  have hc : Continuous (aux a) := by unfold aux; fun_prop
  have h0 : (0 : ℝ) ∈ Icc 0 (cap a) := left_mem_Icc.mpr ha.cap_pos.le
  have hl : 0 < lo (aux a 0) := by
    have hm : 0 < massQ (aux a 0) := add_pos (ha 0) (ha 1)
    have he := aux_gap ha.nn 0
    apply half_pos
    exact sub_pos.mpr (lt_of_not_ge fun h => by
      nlinarith only [he,pow_le_pow_left₀ hm.le h 2,sq_pos_of_pos ha.cap_pos])
  have hb : ContinuousAt (fun t => t / (2*lo (aux a t))) 0 :=
    continuousAt_id.div (continuousAt_const.mul (continuous_lo.comp hc).continuousAt)
      (mul_pos (by norm_num) hl).ne'
  have h := hb.eventually_lt (sum_cont hr ha h0) (by
    rw [zero_div]; exact (sum_reg hr ha h0).kappa_pos)
  filter_upwards [Ioo_mem_nhdsGT ha.cap_pos,h.filter_mono nhdsWithin_le_nhds] with y hy he
  exact sub_pos.mpr ((aux_reg ha hy).kappa_upper.trans_lt he)

theorem gap_negative (hr : Reg R) (ha : good a) :
    ∀ᶠ y in 𝓝[<] (cap a), gap R a y < 0 := by
  have hc : Continuous (aux a) := by unfold aux; fun_prop
  have ht : cap a ∈ Icc 0 (cap a) := right_mem_Icc.mpr ha.cap_pos.le
  have hu : 0 < hi (aux a (cap a)) := half_pos
    (add_pos_of_pos_of_nonneg (add_pos (ha 0) (ha 1)) (rad_nn _))
  have he := (((continuous_hi.comp hc).continuousAt.log hu.ne').sub
    (((sum_cont hr ha ht).mul (continuousAt_const (y := (2:ℝ)) |>.mul
      (continuous_rad.comp hc).continuousAt)).div continuousAt_id ha.cap_pos.ne')).rexp
  have h := (continuous_lo.comp hc).continuousAt.eventually_lt he (by
    simp only [Function.comp_apply,aux_end ha.nn]
    exact exp_pos _)
  filter_upwards [Ioo_mem_nhdsLT ha.cap_pos,h.filter_mono nhdsWithin_le_nhds] with y hy hl
  exact sub_neg.mpr (((aux_reg ha hy).lower_iff _).mpr hl)

theorem gap_root (hr : Reg R) (ha : good a) :
    ∃ t ∈ Ioo 0 (cap a), gap R a t = 0 := by
  obtain ⟨u,hu,hp⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT ha.cap_pos)).and
    (gap_positive hr ha)).exists
  obtain ⟨v,hv,hn⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hu.2)).and
    (gap_negative hr ha)).exists
  have hi : Icc u v ⊆ Ioo 0 (cap a) := Icc_subset_Ioo hu.1 hv.2
  have h : ContinuousOn (gap R a) (Icc u v) := by
    intro t ht
    have hr' := aux_reg ha (hi ht)
    exact (gap_deriv hr' (hr'.add hr.2.le hr.1.le)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hv.1.le h (show (0 : ℝ) ∈ Icc _ _ from ⟨hn.le,hp.le⟩)
  exact ⟨t,hi ht,he⟩

end StrongAdditivity.Bloch
