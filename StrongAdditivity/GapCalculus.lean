import StrongAdditivity.StationaryPath
import StrongAdditivity.MonotoneSlope

/-! # Optimality from the vanishing off-diagonal logarithmic difference -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

variable {R : Q} {a : Rows} {t : ℝ}

theorem cont_surplus (R : Q) (a : Rows) : Continuous (surplus R a) := by
  have hc : Continuous (aux a) := by unfold aux; fun_prop
  exact (continuous_entropySum.comp (hc.add continuous_const)).sub (continuous_entropySum.comp hc)

theorem surplus_deriv (ht : Reg (aux a t)) (hw : Reg (aux a t + R)) :
    HasDerivAt (surplus R a) (gap R a t) t := by
  have h1 := aux_moves a t
  have h2 := h1.add (still R t)
  rw [add_zero] at h2
  have h := (h2.entropy hw).sub (h1.entropy ht)
  simp only [pair_ax,grad_kappa,mul_one] at h
  exact h

theorem gap_deriv (ht : Reg (aux a t)) (hw : Reg (aux a t + R)) :
    HasDerivAt (gap R a)
      (off (response (aux a t + R) axis) - off (response (aux a t) axis)) t := by
  have h1 := aux_moves a t
  have h2 := h1.add (still R t)
  rw [add_zero] at h2
  exact (h2.kappa hw).sub (h1.kappa ht)

theorem gap_anti (hr : cone R) (hm : 0 < massQ R) (hx : 0 ≤ off R) (ha : good a) :
    AntitoneOn (gap R a) (Ioo 0 (cap a)) := by
  have hd (t : ℝ) (ht : t ∈ Ioo 0 (cap a)) :=
    gap_deriv (aux_reg ha ht) ((aux_reg ha ht).add hr hx)
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' := interior_subset ht
    rw [(hd t ht').deriv]
    exact sub_nonpos.mpr (slope_le (aux_reg ha ht') hr hm ((aux_reg ha ht').add hr hx))

theorem surplus_max (hr : cone R) (hm : 0 < massQ R) (hx : 0 ≤ off R) (ha : good a)
    (ht : t ∈ Ioo 0 (cap a)) (hg : gap R a t = 0) :
    IsMaxOn (surplus R a) (Icc 0 (cap a)) t := by
  have hg' := gap_anti hr hm hx ha
  have hd (x : ℝ) (h : x ∈ Ioo 0 (cap a)) :=
    surplus_deriv (aux_reg ha h) ((aux_reg ha h).add hr hx)
  intro u hu
  rcases le_total u t with h|h
  · have hsub : interior (Icc u t) ⊆ Ioo 0 (cap a) := by
      rw [interior_Icc]
      exact Ioo_subset_Ioo hu.1 ht.2.le
    refine monotoneOn_of_deriv_nonneg (convex_Icc u t) (cont_surplus R a).continuousOn
      (fun x hx => (hd x (hsub hx)).differentiableAt.differentiableWithinAt) ?_
      (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
    intro x hx
    rw [(hd x (hsub hx)).deriv,← hg]
    exact hg' (hsub hx) ht (interior_subset hx).2
  · have hsub : interior (Icc t u) ⊆ Ioo 0 (cap a) := by
      rw [interior_Icc]
      exact Ioo_subset_Ioo ht.1.le hu.2
    refine antitoneOn_of_deriv_nonpos (convex_Icc t u) (cont_surplus R a).continuousOn
      (fun x hx => (hd x (hsub hx)).differentiableAt.differentiableWithinAt) ?_
      (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
    intro x hx
    rw [(hd x (hsub hx)).deriv,← hg]
    exact hg' ht (hsub hx) (interior_subset hx).1

end StrongAdditivity.Bloch
