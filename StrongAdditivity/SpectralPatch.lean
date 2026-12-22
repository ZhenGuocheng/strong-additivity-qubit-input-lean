import StrongAdditivity.EntropyLift
import StrongAdditivity.SpectralAnalytic

/-! # A local holomorphic minorant for the lifted spectral sum -/

noncomputable section
namespace StrongAdditivity.Reflection
open Polynomial Matrix Filter Topology
open scoped Matrix.Norms.Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Complex

theorem up_diff {e : ℝ} {z : ℂ} (hz : 0 < e + z.im) :
    DifferentiableAt ℂ (up e) z := by
  have h : (e : ℂ) - z * I ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl (by simpa using hz))
  have ht := (differentiableAt_log h).comp z
    (show DifferentiableAt ℂ (fun w => (e : ℂ) - w * I) z by fun_prop)
  exact ((differentiableAt_id.pow 2).mul ht).sub (by fun_prop)

theorem threshold {S : Set ℂ} (h : S.Finite) {e : ℝ} (he : 0 < e) :
    ∃ t : ℝ, 0 < t ∧ 2*t < e ∧ ∀ z ∈ S, z.im < 0 → z.im < -t := by
  induction S, h using Set.Finite.induction_on with
  | empty => exact ⟨e/4, by linarith, by linarith, by simp⟩
  | @insert a S ha hS ih =>
    obtain ⟨t,ht,hb,hs⟩ := ih
    by_cases hg : a.im < 0
    · refine ⟨min t (-a.im/2), lt_min ht (by linarith), ?_, ?_⟩
      · linarith [min_le_left t (-a.im/2)]
      intro z hz hz'
      rcases Set.mem_insert_iff.mp hz with rfl|h
      · linarith [min_le_right t (-z.im/2)]
      · linarith [min_le_left t (-a.im/2), hs z h hz']
    · refine ⟨t,ht,hb,?_⟩
      intro z hz hz'
      rcases Set.mem_insert_iff.mp hz with rfl|h
      · exact (hg hz').elim
      exact hs z h hz'

theorem lift_patch (A : Matrix ι ι ℂ) {e : ℝ} (he : 0 < e) :
    ∃ U : Set ℂ, ∃ f : ℂ → ℂ, IsOpen U ∧ spectrum ℂ A ⊆ U ∧
      DifferentiableOn ℂ f U ∧ (∀ z, (f z).re ≤ liftE e z) ∧
      ∀ z ∈ spectrum ℂ A, (f z).re = liftE e z := by
  obtain ⟨t,ht,hb,hs⟩ := threshold (spec_finite A) he
  let U := {z : ℂ | z.im ≠ -t}
  let f := fun z : ℂ => if -t < z.im then up e z else up e (-z)
  refine ⟨U,f,isOpen_ne_fun continuous_im continuous_const, ?_, ?_, ?_, ?_⟩
  · intro z hz
    change z.im ≠ -t
    by_cases h : z.im < 0
    · exact (hs z hz h).ne
    linarith
  · intro z hz
    rcases lt_or_gt_of_ne (show z.im ≠ -t from hz) with h|h
    · have hd := (up_diff (z := -z) (e := e) (by rw [neg_im]; linarith)).comp z
        (differentiableAt_id.neg : DifferentiableAt ℂ (fun z => -z) z)
      apply DifferentiableAt.differentiableWithinAt
      exact hd.congr_of_eventuallyEq ((continuous_im.continuousAt.eventually
        (gt_mem_nhds h)).mono fun x hx => ite_eq_right (not_lt.mpr (le_of_lt hx)))
    · apply DifferentiableAt.differentiableWithinAt
      exact (up_diff (by linarith : 0 < e + z.im)).congr_of_eventuallyEq
        ((continuous_im.continuousAt.eventually (lt_mem_nhds h)).mono fun x hx => ite_eq_left hx)
  · intro z
    unfold f liftE
    split_ifs with h g g
    · exact le_rfl
    · simpa only [neg_neg] using up_dominates (z := -z) (e := e)
        (by rw [neg_im]; linarith) (by rw [neg_im]; linarith)
    · linarith
    · exact le_rfl
  · intro z hz
    unfold f liftE
    split_ifs with h g g
    · rfl
    · linarith [hs z hz (lt_of_not_ge g)]
    · linarith
    · rfl

end StrongAdditivity.Reflection
