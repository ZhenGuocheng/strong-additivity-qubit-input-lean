import StrongAdditivity.ZeroCluster
import StrongAdditivity.CenterError

/-! # Analytic branches away from the zero cluster -/

noncomputable section
namespace StrongAdditivity.Reflection
open Polynomial Matrix Filter Topology
open scoped Matrix.Norms.Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Complex
open scoped ComplexOrder
variable {A B : Matrix ι ι ℂ}

def sectionLog (r : ℝ) (x : ℂ) : ℂ :=
  if ‖x‖ < r then 0 else x ^ 2 * signedLog x

def region (r : ℝ) := {x : ℂ | ‖x‖ < r ∨ r < |x.re|}

theorem region_open (r : ℝ) : IsOpen (region r) :=
  (isOpen_lt continuous_norm continuous_const).union
    (isOpen_lt continuous_const continuous_re.abs)

theorem outside_section {r : ℝ} {x : ℂ} (h : r < |x.re|) :
    sectionLog r x = x ^ 2 * signedLog x :=
  ite_eq_right (not_lt_of_ge (h.le.trans (abs_re_le_norm _)))

theorem section_diff {r : ℝ} (hr : 0 < r) :
    DifferentiableOn ℂ (sectionLog r) (region r) := by
  intro x hx
  apply DifferentiableAt.differentiableWithinAt
  rcases hx with h|h
  · exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq
      ((continuous_norm.continuousAt.eventually (gt_mem_nhds h)).mono fun z hz => ite_eq_left hz)
  have ht := continuous_re.abs.continuousAt.eventually (lt_mem_nhds h)
  rcases lt_or_gt_of_ne (abs_pos.mp (hr.trans h)) with hn|hp
  · have g : -x ∈ slitPlane := Or.inl (by rw [neg_re]; linarith)
    have hd := (differentiableAt_log g).comp x (differentiableAt_id.neg :
      DifferentiableAt ℂ (fun z => -z) x)
    apply ((differentiableAt_id.pow 2).mul hd).congr_of_eventuallyEq
    filter_upwards [ht,continuous_re.continuousAt.eventually (gt_mem_nhds hn)] with z hz hz'
    rw [outside_section hz,signedLog,ite_eq_right (not_le_of_gt hz')]
    rfl
  · have hd := differentiableAt_log (show x ∈ slitPlane from Or.inl hp)
    apply ((differentiableAt_id.pow 2).mul hd).congr_of_eventuallyEq
    filter_upwards [ht,continuous_re.continuousAt.eventually (lt_mem_nhds hp)] with z hz hz'
    rw [outside_section hz,signedLog,ite_eq_left (le_of_lt hz')]
    rfl

theorem section_real (r : ℝ) (x : ℝ) : (sectionLog r x).im = 0 := by
  have hg : (signedLog x).im = 0 := by
    rw [signedLog,ofReal_re]
    split
    · rw [log_im]; exact arg_ofReal_of_nonneg (by assumption)
    · rw [← ofReal_neg,log_im]
      exact arg_ofReal_of_nonneg (by linarith)
  unfold sectionLog
  split <;> simp [sq,hg]

theorem Cluster.in_region (H : Cluster A B) (ha : A.IsHermitian) :
    ∀ᶠ w in 𝓝 (0 : ℂ), spectrum ℂ (pencil A B w) ⊆ region H.radius := by
  have he : spectrum ℂ A ⊆ region H.radius := by
    intro x hx
    rcases H.gap x hx with h|h
    · exact Or.inl (by simpa [h] using H.pos)
    · have hv : (x.re : ℂ) = x := Complex.ext rfl (spec_real ha hx).symm
      rw [← hv,norm_real,Real.norm_eq_abs] at h
      exact Or.inr h
  have hp : Tendsto (pencil A B) (𝓝 0) (𝓝 A) := by
    simpa [pencil] using (cont_pencil A B).tendsto 0
  exact (hp.eventually (spec_near (A := A) (p := fun z => z ∈ region H.radius)
    fun x hx => (region_open _).mem_nhds (he hx))).mono fun _ h _ hx => h _ hx

def Cluster.localSum (H : Cluster A B) (w : ℂ) :=
  spectralSum (pencil A B w) (sectionLog H.radius)

theorem Cluster.analytic (H : Cluster A B) (ha : A.IsHermitian) :
    ∀ᶠ w in 𝓝 (0 : ℂ), DifferentiableAt ℂ H.localSum w :=
  (H.in_region ha).mono fun w hw =>
    diff_sum (diff_pencil _ _ w) (region_open _) hw (section_diff H.pos)

theorem Cluster.real_sum (H : Cluster A B) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (t : ℝ) : (H.localSum t).im = 0 := by
  have hh : (pencil A B t).IsHermitian := ha.add (hb.smul (by simp [IsSelfAdjoint]))
  rw [localSum,spectral_h hh,im_sum]
  exact Finset.sum_eq_zero fun i _ => section_real _ _

end StrongAdditivity.Reflection
