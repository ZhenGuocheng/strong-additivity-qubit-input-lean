import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # A maximum principle by local holomorphic support -/

noncomputable section
namespace StrongAdditivity.Reflection
open Filter Topology Complex

def Supported (h : ℂ → ℝ) (x : ℂ) : Prop :=
  ∃ f : ℂ → ℂ, (f x).re = h x ∧
    (∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z) ∧ ∀ᶠ z in 𝓝 x, (f z).re ≤ h z

theorem Supported.add {h : ℂ → ℝ} {x : ℂ} (h1 : Supported h x)
    {g : ℂ → ℂ} (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ g z) :
    Supported (fun z => h z + (g z).re) x := by
  obtain ⟨f,he,hd,hf⟩ := h1
  refine ⟨fun z => f z + g z,by simp only [add_re,he],?_,?_⟩
  · filter_upwards [hd,hg] with z h1 h2 using h1.add h2
  · filter_upwards [hf] with z hz using add_le_add hz le_rfl

theorem Supported.flat {h : ℂ → ℝ} {x : ℂ} (h1 : Supported h x) (hm : IsLocalMax h x) :
    ∀ᶠ z in 𝓝 x, h z = h x := by
  obtain ⟨f,he,hd,hf⟩ := h1
  have ht : IsLocalMax (norm ∘ fun z => exp (f z)) x := by
    filter_upwards [hf,hm] with y hy hxy
    simpa only [Function.comp_apply,norm_exp,Real.exp_le_exp,he] using
      (show Real.exp (f y).re ≤ Real.exp (f x).re from Real.exp_le_exp.mpr
        (hy.trans (hxy.trans he.ge)))
  have hc := norm_eventually_eq_of_isLocalMax (hd.mono fun z hz => hz.cexp) ht
  filter_upwards [hc,hf,hm] with z h1 h2 h3
  rw [norm_exp,norm_exp,Real.exp_eq_exp,he] at h1
  exact le_antisymm h3 (h1 ▸ h2)

theorem max_boundary {S : Set ℂ} {h : ℂ → ℝ} (hs : IsCompact S) (hc : ContinuousOn h S)
    (hd : ∀ z ∈ interior S, Supported h z) {p : ℂ} (hp : p ∈ S) :
    ∃ z ∈ S, z ∉ interior S ∧ h p ≤ h z := by
  obtain ⟨x,hx,hm⟩ := hs.exists_isMaxOn ⟨p,hp⟩ hc
  let K := {y ∈ S | h y = h x}
  have hk : IsCompact K := hs.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed hs.isClosed isClosed_singleton) (fun _ h => h.1)
  obtain ⟨y,hy,ht⟩ := hk.exists_isMaxOn ⟨x,hx,rfl⟩ continuous_re.continuousOn
  refine ⟨y,hy.1,?_,(hm hp).trans_eq hy.2.symm⟩
  intro hi
  have hh := mem_interior_iff_mem_nhds.mp hi
  have hm' : IsLocalMax h y := by
    filter_upwards [hh] with z hz using (hm hz).trans_eq hy.2.symm
  have he := (hd _ hi).flat hm'
  have hu : ∀ᶠ z in 𝓝 y, z.re ≤ y.re := by
    filter_upwards [he,hh] with z hz hzs using ht (show z ∈ K from ⟨hzs,hz.trans hy.2⟩)
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp hu
  have hg := @hr' ( y + ((r/2 : ℝ) : ℂ)) (by
    rw [dist_eq_norm,add_sub_cancel_left,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith)
  simp only [add_re,ofReal_re] at hg
  linarith

theorem max_boundary_limit {S : Set ℂ} {h : ℝ → ℂ → ℝ} (hs : IsCompact S)
    (hc : Continuous (fun a : ℝ × S => h a.1 a.2))
    (hd : ∀ e : ℝ, 0 < e → ∀ z ∈ interior S, Supported (h e) z) {p : ℂ} (hp : p ∈ S) :
    ∃ z ∈ S, z ∉ interior S ∧ h 0 p ≤ h 0 z := by
  let K := S ∩ (interior S)ᶜ
  have hk : IsCompact K := hs.inter_right isOpen_interior.isClosed_compl
  let := isCompact_iff_compactSpace.mp hk
  let B := {a : ℝ × K | h a.1 p ≤ h a.1 a.2}
  have hb : IsClosed (Prod.fst '' B) := by
    apply isClosedMap_fst_of_compactSpace
    apply isClosed_le
    · exact hc.comp (continuous_fst.prodMk (continuous_const (y := (⟨p,hp⟩ : S))))
    · exact hc.comp (continuous_fst.prodMk (show Continuous (fun q : ℝ × K =>
        (⟨q.2.val,q.2.property.1⟩ : S)) from
        (continuous_subtype_val.comp continuous_snd).subtype_mk _))
  have hb' : Set.Ioi (0 : ℝ) ⊆ Prod.fst '' B := by
    intro e he
    have ht : ContinuousOn (h e) S := continuousOn_iff_continuous_domRestrict.mpr
      (hc.comp (continuous_const.prodMk continuous_id))
    obtain ⟨z,hz,hz',hm⟩ := max_boundary hs ht (hd e he) hp
    exact ⟨(e,⟨z,hz,hz'⟩),hm,rfl⟩
  have h0 : 0 ∈ Prod.fst '' B := closure_minimal hb' hb (by simp [closure_Ioi])
  obtain ⟨⟨e,⟨z,hz,hz'⟩⟩,he,h0'⟩ := h0
  change e = 0 at h0'
  subst e
  exact ⟨z,hz,hz',he⟩

end StrongAdditivity.Reflection
