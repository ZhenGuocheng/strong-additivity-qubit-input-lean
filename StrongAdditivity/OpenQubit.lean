import StrongAdditivity.WeightBoundary
import StrongAdditivity.BlochVelocity

/-! # Positive coordinates in the interior of the real qubit cone -/

noncomputable section
namespace StrongAdditivity.Columns
open Set Filter Topology

open Bloch

theorem interior_reg {P : Q} (h : ∀ᶠ A in 𝓝 P, cone A ∧ 0 ≤ off A) : Reg P := by
  let X := fun t : ℝ => (massQ P,off P-t,diff P)
  let Y := fun t : ℝ => (massQ P-t,off P,diff P)
  have hx : Continuous X := by unfold X; fun_prop
  have hy : Continuous Y := by unfold Y; fun_prop
  have hx0 : X 0 = P := by simp [X,massQ,off,diff]
  have hy0 : Y 0 = P := by simp [Y,massQ,off,diff]
  have h1 : Tendsto X (𝓝[>] 0) (𝓝 P) := by
    simpa only [hx0] using (hx.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have h2 : Tendsto Y (𝓝[>] 0) (𝓝 P) := by
    simpa only [hy0] using (hy.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  obtain ⟨t,ht,hx',hy'⟩ := ((eventually_mem_set.mpr
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).and
    ((h1.eventually h).and (h2.eventually h))).exists
  have hu : 0 ≤ off P - t := hx'.2
  have hv : rad P ≤ massQ P - t := hy'.1
  change 0 < t at ht
  constructor <;> linarith

theorem reg_near {A : Q} (h : Reg A) : ∀ᶠ B in 𝓝 A, Reg B := by
  have hx : Continuous off := continuous_snd.fst
  have hm : Continuous massQ := continuous_fst
  have hr : Continuous rad := by unfold rad off diff; fun_prop
  exact (hx.continuousAt.eventually (Ioi_mem_nhds h.1)).and
    (hr.continuousAt.eventually_lt hm.continuousAt h.2)

theorem positive_image {J : Type} [Fintype J] {w : J → ℝ} (hw : Full w)
    (L : (J → ℝ) ≃ₗ[ℝ] Q) : ∀ᶠ A in 𝓝 (L w), Full (L.symm A) := by
  have he : Tendsto L.symm (𝓝 (L w)) (𝓝 w) := by
    have hc : Continuous L.symm := L.symm.toContinuousLinearEquiv.continuous
    simpa only [L.symm_apply_apply] using hc.tendsto (L w)
  exact he.eventually hw.near

end StrongAdditivity.Columns
