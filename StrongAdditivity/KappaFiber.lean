import StrongAdditivity.GapSmooth
import StrongAdditivity.AuxiliarySlope

/-! # Perturbing a qubit at fixed trace and fixed off-diagonal logarithm -/

noncomputable section
namespace StrongAdditivity.Columns
open Set Filter Topology

open Bloch

def tilt (A : Q) (p : ℝ × ℝ) : Q := (massQ A,off A+p.2,diff A+p.1)

theorem tilt_zero (A : Q) : tilt A (0,0) = A := by simp [tilt,massQ,off,diff]

theorem log_level {A : Q} (ha : Reg A) {P : Q → Prop} (hp : ∀ᶠ B in 𝓝 A, P B) :
    ∃ B, P B ∧ massQ B = massQ A ∧ B ≠ A ∧ kappa B = kappa A := by
  let F := fun p : ℝ × ℝ => kappa (tilt A p)
  have ht : ContDiffAt ℝ 1 (tilt A) (0,0) := by unfold tilt; fun_prop
  have hr : Reg (tilt A (0,0)) := by rwa [tilt_zero]
  have hc : ContDiffAt ℝ 1 F (0,0) := (kappa_smooth hr).comp (0,0) ht
  have hh : Moves (fun t => tilt A (0,t)) axis 0 :=
    ⟨hasDerivAt_const _ _,(hasDerivAt_id' _).const_add _,hasDerivAt_const (0 : ℝ) (diff A + 0)⟩
  have he := hh.kappa hr
  have hn : off (response (tilt A (0,0)) axis) ≠ 0 := by
    rw [← axis_pair,response_eval hr]
    exact (curvature_positive hr axis (by simp [axis,off])).ne'
  obtain ⟨f,hf,hc',hg⟩ := implicit_line hc he hn
  have hx : ContinuousAt (fun s => tilt A (s,f s)) 0 := by
    have hz : Continuous (tilt A) := by unfold tilt; fun_prop
    exact hz.continuousAt.comp (f := fun s => (s,f s)) (continuousAt_id.prodMk hc'.continuousAt)
  have h0 : ∀ᶠ s in 𝓝 (0:ℝ), P (tilt A (s,f s)) :=
    hx.eventually (by simpa only [hf,tilt_zero] using hp)
  obtain ⟨s,hs,hs',he'⟩ := ((eventually_mem_set.mpr
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).and
    ((h0.and hg).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨_,hs',rfl,?_,?_⟩
  · intro e
    have h : diff A + s = diff A := congrArg diff e
    exact (ne_of_gt (show 0 < s from hs)) (by linarith)
  · simpa only [F,tilt_zero] using he'

end StrongAdditivity.Columns
