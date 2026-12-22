import StrongAdditivity.SpectralMinorant
import StrongAdditivity.PencilRayleigh

/-! # Comparison of two Hermitian pencils on compact subsets of the upper half-plane -/

noncomputable section
namespace StrongAdditivity.Reflection
open Polynomial Matrix Filter Topology
open scoped Matrix.Norms.Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Complex
open scoped ComplexOrder
set_option maxHeartbeats 600000
variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
theorem diff_pencil (A B : Matrix ι ι ℂ) : Differentiable ℂ (pencil A B) :=
  by unfold pencil; fun_prop

omit [DecidableEq ι] in
theorem cont_pencil (A B : Matrix ι ι ℂ) : Continuous (pencil A B) :=
  (diff_pencil A B).continuous

theorem positive_branch {C D : Matrix κ κ ℂ} (hc : C.IsHermitian) (hd : D.PosSemidef)
    {z : ℂ} (hz : 0 ≤ z.im) {u : ℂ} (hu : u ∈ spectrum ℂ (pencil C D z)) :
    0 ≤ u.im := by
  obtain ⟨v,hv,rfl⟩ := rayleigh hc hd.isHermitian hu
  simpa using mul_nonneg hz (ray_pos hd hv)

theorem negative_support {C D : Matrix κ κ ℂ} (hc : C.IsHermitian) (hd : D.PosSemidef)
    {a : ℂ} (ha : 0 < a.im) {e : ℝ} (he : 0 < e)
    {h : ℂ → ℝ} (hh : Supported h a) :
    Supported (fun z => h z - liftTrace e (pencil C D z)) a := by
  obtain ⟨f,hf,hf',hl⟩ := hh
  have ht (z : ℂ) (hz : 0 < z.im) :
      (spectralSum (pencil C D z) (up e)).re = liftTrace e (pencil C D z) := by
    rw [sum_re,liftTrace,abs_of_pos he]
    exact sum_congr fun x hx => (ite_eq_left (positive_branch hc hd hz.le hx)).symm
  refine ⟨fun z => f z - spectralSum (pencil C D z) (up e),?_,?_,?_⟩
  · rw [sub_re,hf,ht a ha]
  · filter_upwards [hf', continuous_im.continuousAt.eventually (lt_mem_nhds ha)] with z hz hz'
    apply hz.sub
    apply diff_sum (diff_pencil C D z) (isOpen_lt continuous_const continuous_im :
      IsOpen {x : ℂ | -e < x.im})
    · exact fun x hx => lt_of_lt_of_le (neg_lt_zero.mpr he) (positive_branch hc hd (le_of_lt hz') hx)
    · intro x hx
      exact (up_diff (by change -e < x.im at hx; linarith)).differentiableWithinAt
  · filter_upwards [hl, continuous_im.continuousAt.eventually (lt_mem_nhds ha)] with z hz hz'
    rw [sub_re,ht z hz']
    exact sub_le_sub hz le_rfl

def disparity (A B : Matrix ι ι ℂ) (C D : Matrix κ κ ℂ) (z : ℂ) :=
  liftTrace 0 (pencil A B z) - liftTrace 0 (pencil C D z)

theorem cont_disparity (A B : Matrix ι ι ℂ) (C D : Matrix κ κ ℂ) :
    Continuous (disparity A B C D) := by
  let f := fun z => ((0 : ℝ), pencil A B z)
  let g := fun z => ((0 : ℝ), pencil C D z)
  have hf : Continuous f := continuous_const.prodMk (cont_pencil A B)
  have hg : Continuous g := continuous_const.prodMk (cont_pencil C D)
  have hm := ((cont_liftTrace (ι := ι)).comp hf).sub ((cont_liftTrace (ι := κ)).comp hg)
  simp only [Function.comp_def,f,g] at hm
  unfold disparity
  exact hm

theorem pencil_max (A B : Matrix ι ι ℂ) {C D : Matrix κ κ ℂ}
    (hc : C.IsHermitian) (hd : D.PosSemidef)
    {S : Set ℂ} (hs : IsCompact S) (hu : ∀ z ∈ interior S, 0 < z.im)
    {b : ℂ → ℂ} (hb : ∀ z ∈ S, DifferentiableAt ℂ b z) {p : ℂ} (hp : p ∈ S) :
    ∃ z ∈ S, z ∉ interior S ∧ disparity A B C D p + (b p).re ≤ disparity A B C D z + (b z).re := by
  let h := fun e z => liftTrace e (pencil A B z) - liftTrace e (pencil C D z) + (b z).re
  apply max_boundary_limit (h := h) hs _ _ hp
  · have hg : ContinuousOn b S := fun z hz => (hb z hz).continuousAt.continuousWithinAt
    have hl : Continuous (fun a : ℝ × S => (a.2 : ℂ)) := continuous_subtype_val.comp continuous_snd
    exact ((cont_liftTrace.comp (continuous_fst.prodMk ((cont_pencil A B).comp hl))).sub
      (cont_liftTrace.comp (continuous_fst.prodMk ((cont_pencil C D).comp hl)))).add
      (continuous_re.comp ((continuousOn_iff_continuous_domRestrict.mp hg).comp continuous_snd))
  · intro e he a ha
    exact (negative_support hc hd (hu _ ha) he (liftTrace_support (diff_pencil A B) he a)).add
      (Filter.Eventually.mono (show ∀ᶠ x in 𝓝 a, x ∈ S from mem_interior_iff_mem_nhds.mp ha) hb)

end StrongAdditivity.Reflection
