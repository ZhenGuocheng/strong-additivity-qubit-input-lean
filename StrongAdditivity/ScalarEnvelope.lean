import StrongAdditivity.GapCalculus

/-! # The optimized incremental trace with prescribed masses -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

def optimum (R : Q) (a : Rows) :=
  sSup ((fun u => surplus R a (u * cap a)) '' Icc (0:ℝ) 1)

def envelope (d : ℝ) (D : Data) := optimum (visible D.1 d) D.2 - cells D.1

theorem continuous_cap : Continuous cap := by unfold cap; fun_prop
theorem cont_cells : Continuous cells := by
  exact continuous_finsetSum _ fun i _ =>
    Real.continuous_mul_log.comp (continuous_apply i)

theorem cont_visible : Continuous (fun u : ℝ × Tab => visible u.2 u.1) := by
  unfold visible gram col column bias
  fun_prop

theorem cont_optimum : Continuous (fun u : Q × Rows => optimum u.1 u.2) := by
  let f := fun (u : Q × Rows) (t : ℝ) => surplus u.1 u.2 (t * cap u.2)
  apply isCompact_Icc.continuous_sSup (f := f)
  let g := fun (u : (Q × Rows) × ℝ) => aux u.1.2 (u.2 * cap u.1.2)
  have hg : Continuous g := by unfold g aux cap; fun_prop
  exact (continuous_entropySum.comp (hg.add continuous_fst.fst)).sub
    (continuous_entropySum.comp hg)

theorem cont_envelope : Continuous (fun p : ℝ × Data => envelope p.1 p.2) := by
  have hv : Continuous (fun p : ℝ × Data => visible p.2.1 p.1) :=
    cont_visible.comp (continuous_fst.prodMk continuous_snd.fst)
  exact (cont_optimum.comp (hv.prodMk continuous_snd.snd)).sub
    (cont_cells.comp continuous_snd.fst)

theorem optimum_image (R : Q) (a : Rows) :
    optimum R a = sSup (surplus R a '' Icc 0 (cap a)) := by
  unfold optimum
  congr 1
  ext t
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨_,⟨mul_nonneg hu.1 (cap_nn _),
      mul_le_of_le_one_left (cap_nn _) hu.2⟩,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    rcases (cap_nn a).eq_or_lt with h|h
    · have he := le_antisymm (hu.2.trans_eq h.symm) hu.1
      exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp only [zero_mul,he]⟩
    · exact ⟨u / cap a,⟨div_nonneg hu.1 h.le,(div_le_one h).mpr hu.2⟩,
        by simp only [div_mul_cancel₀ _ h.ne']⟩

theorem optimum_attained (R : Q) (a : Rows) :
    ∃ t ∈ Icc 0 (cap a), optimum R a = surplus R a t := by
  obtain ⟨t,ht,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (cap_nn a))
    (cont_surplus R a).continuousOn
  refine ⟨t,ht,?_⟩
  rw [optimum_image]
  exact IsGreatest.csSup_eq ⟨⟨_,ht,rfl⟩,by rintro _ ⟨y,hy,rfl⟩; exact h hy⟩

theorem surplus_le {a : Rows} {t : ℝ} (ht : t ∈ Icc 0 (cap a)) (R : Q) :
    surplus R a t ≤ optimum R a := by
  rw [optimum_image]
  exact le_csSup (isCompact_Icc.image (cont_surplus R a)).bddAbove ⟨t,ht,rfl⟩

theorem optimum_stationary {R : Q} {a : Rows} {t : ℝ} (hr : cone R)
    (hm : 0 < massQ R) (hx : 0 ≤ off R) (ha : good a) (ht : t ∈ Ioo 0 (cap a))
    (hg : gap R a t = 0) : optimum R a = surplus R a t := by
  obtain ⟨y,hy,he⟩ := optimum_attained R a
  apply le_antisymm _ (surplus_le (Ioo_subset_Icc_self ht) R)
  rw [he]
  exact surplus_max hr hm hx ha ht hg hy

end StrongAdditivity.Bloch
