import StrongAdditivity.LocalStationary
import Mathlib.Analysis.Convex.Deriv

/-! # Second derivatives of the optimized scalar objective -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

open Filter Topology

def alongLine (D E : Data) (d : ℝ) (s : ℝ) := envelope d (line D E s)

variable {D E : Data} {d s : ℝ}

theorem envelope_jet (h : interiorData (line D E s)) (hd : 0 < d) :
    DifferentiableAt ℝ (alongLine D E d) s ∧
    ∃ b, HasDerivAt (deriv (alongLine D E d)) b s ∧ b ≤ 0 := by
  obtain ⟨f,hf,he⟩ := local_stationary h hd
  have hv : alongLine D E d =ᶠ[𝓝 s] fun y => value d (line D E y) (f y) :=
    he.mono fun y hy => stationary_value hy.1 hd hy.2.1 hy.2.2
  have ht := he.self_of_nhds
  have hr := aux_reg h.2 ht.2.1
  have hg : gap (visible (line D E s).1 d) (line D E s).2 (f s) = 0 := ht.2.2
  have hdf := (hf.differentiableAt one_ne_zero).hasDerivAt
  have h1 := (line_path D E s).variation hdf hd h.1 hr
  obtain ⟨b,hb,hb'⟩ := (line_path D E s).curvature hdf hd h.1 hr hg
  refine ⟨(h1.congr_of_eventuallyEq hv).differentiableAt,b,?_,hb'⟩
  apply hb.congr_of_eventuallyEq
  have hdv := hv.deriv
  filter_upwards [he,hf.eventually (by simp),hdv] with y hy hf' he'
  have hfy := (hf'.differentiableAt one_ne_zero).hasDerivAt
  have hy' := aux_reg hy.1.2 hy.2.1
  have hgy : gap (visible (line D E y).1 d) (line D E y).2 (f y) = 0 := hy.2.2
  have h₁ := (line_path D E y).variation hfy hd hy.1.1 hy'
  exact he'.trans (h₁.deriv.trans ((first_constant hgy _ _).trans (first_constant hgy _ _).symm))

theorem along_concave (hd : 0 < d) (h : ∀ s ∈ Ioo (0:ℝ) 1, interiorData (line D E s)) :
    ConcaveOn ℝ (Icc 0 1) (alongLine D E d) := by
  have h0 : Continuous (fun y : ℝ => (d,line D E y)) := continuous_const.prodMk (cont_line D E)
  have hc : Continuous (alongLine D E d) := by
    have he := cont_envelope.comp h0
    unfold alongLine
    simpa only [Function.comp_def] using he
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) hc.continuousOn
  · rw [interior_Icc]
    exact fun t ht => (envelope_jet (h t ht) hd).1.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    obtain ⟨_,he,_⟩ := (envelope_jet (h t ht) hd).2
    exact he.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    obtain ⟨_,he,hb⟩ := (envelope_jet (h t ht) hd).2
    exact he.deriv.trans_le hb

end StrongAdditivity.Bloch
