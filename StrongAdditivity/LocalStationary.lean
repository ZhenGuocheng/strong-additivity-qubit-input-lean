import StrongAdditivity.GapSmooth
import StrongAdditivity.GapRoot
import StrongAdditivity.ScalarEnvelope

/-! # A local implicit stationary path for every strictly positive table -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

open Filter Topology

variable {D E : Data} {s t d : ℝ}

theorem interior_eventually (h : interiorData (line D E s)) :
    ∀ᶠ y in 𝓝 s, interiorData (line D E y) := by
  have h1 : ∀ᶠ y in 𝓝 s, pos (line D E y).1 := by
    unfold pos
    rw [eventually_all]
    exact fun i => ((continuous_apply i).comp (cont_line D E).fst).continuousAt.eventually
      (Ioi_mem_nhds (h.1 i))
  have h2 : ∀ᶠ y in 𝓝 s, good (line D E y).2 := by
    unfold good
    rw [eventually_all]
    exact fun i => ((continuous_apply i).comp (cont_line D E).snd).continuousAt.eventually
      (Ioi_mem_nhds (h.2 i))
  exact h1.and h2

theorem local_stationary (h : interiorData (line D E s)) (hd : 0 < d) :
    ∃ f : ℝ → ℝ, ContDiffAt ℝ 1 f s ∧
      ∀ᶠ y in 𝓝 s, interiorData (line D E y) ∧
        f y ∈ Ioo 0 (cap (line D E y).2) ∧ equation D E d (y,f y) = 0 := by
  have hr := visible_reg h.1 hd
  obtain ⟨t,ht,hg⟩ := gap_root hr h.2
  have hT := aux_reg h.2 ht
  have hW := hT.add hr.2.le hr.1.le
  have hc := smooth_equation h.1 hd hT
  have hs := gap_deriv hT hW
  have hy := slope_strict hT hr.2 hr.1.le (sub_eq_zero.mp hg)
  obtain ⟨f,hf,hf',he⟩ := implicit_line (F := equation D E d) hc hs (sub_neg.mpr hy).ne
  have h1 : ∀ᶠ y in 𝓝 s, 0 < f y :=
    hf'.continuousAt.eventually (Ioi_mem_nhds (hf.symm ▸ ht.1))
  have h2 : ∀ᶠ y in 𝓝 s, f y < cap (line D E y).2 :=
    hf'.continuousAt.eventually_lt (continuous_cap.comp (cont_line D E).snd).continuousAt
      (by rw [hf]; exact ht.2)
  refine ⟨f,hf',?_⟩
  filter_upwards [interior_eventually h,h1,h2,he] with y h0 hp hq hk
  exact ⟨h0,⟨hp,hq⟩,hk.trans hg⟩

theorem stationary_value {X : Data} (h : interiorData X) (hd : 0 < d)
    (ht : t ∈ Ioo 0 (cap X.2)) (hg : gap (visible X.1 d) X.2 t = 0) :
    envelope d X = value d X t := by
  have hr := visible_reg h.1 hd
  rw [envelope,value,optimum_stationary hr.2.le hr.mass hr.1.le h.2 ht hg]

end StrongAdditivity.Bloch
