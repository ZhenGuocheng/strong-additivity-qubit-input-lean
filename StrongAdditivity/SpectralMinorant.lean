import StrongAdditivity.SpectralPatch
import StrongAdditivity.LiftMaximum

/-! # Subharmonicity along a matrix family -/

noncomputable section
namespace StrongAdditivity.Reflection
open Polynomial Matrix Filter Topology
open scoped Matrix.Norms.Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Complex

def liftTrace (e : ℝ) (A : Matrix ι ι ℂ) := spectralSum A (liftE |e|)

theorem cont_liftTrace : Continuous (fun a : ℝ × Matrix ι ι ℂ => liftTrace a.1 a.2) := by
  let f := fun (e : ℝ) (z : ℂ) => (liftE |e| z : ℂ)
  have ht : Continuous (fun p : ℝ × Matrix ι ι ℂ => spectralSum p.2 (f p.1)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply sum_limit continuous_snd.continuousAt
    intro x hx
    have h : Tendsto (fun u : (ℝ × Matrix ι ι ℂ) × ℂ => (u.1.1,u.2)) (𝓝 p ×ˢ 𝓝 x)
        (𝓝 (p.1,x)) :=
      (continuous_fst.continuousAt.tendsto.comp tendsto_fst).prodMk_nhds tendsto_snd
    exact (continuous_ofReal.comp liftE_cont).continuousAt.tendsto.comp h
  simpa only [Function.comp_def,sum_re,f,ofReal_re,liftTrace] using continuous_re.comp ht

theorem liftTrace_support {M : ℂ → Matrix ι ι ℂ} (hM : Differentiable ℂ M)
    {e : ℝ} (he : 0 < e) (a : ℂ) : Supported (fun z => liftTrace e (M z)) a := by
  obtain ⟨U,f,hu,hs,hd,hl,hf⟩ := lift_patch (M a) he
  refine ⟨fun z => spectralSum (M z) f, ?_, ?_, ?_⟩
  · change (spectralSum (M a) f).re = liftTrace e (M a)
    rw [sum_re,liftTrace,abs_of_pos he]
    exact sum_congr hf
  · have ht := spec_near (A := M a) (p := fun x => x ∈ U)
      fun x hx => hu.mem_nhds (hs hx)
    filter_upwards [(hM a).continuousAt.eventually ht] with y hy
    exact diff_sum (hM y) hu (fun _ hx => hy _ hx) hd
  · filter_upwards with z
    rw [sum_re,liftTrace,abs_of_pos he]
    exact sum_le fun x _ => hl x

end StrongAdditivity.Reflection
