import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # A scalar implicit equation along a real parameter -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

open Filter Topology

theorem invertible_line (L : ℝ →L[ℝ] ℝ) (h : L 1 ≠ 0) : L.IsInvertible := by
  let K := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := K)
  · apply ContinuousLinearMap.ext_ring
    change L ((L 1)⁻¹ • (1 : ℝ)) = 1
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ h]
  · apply ContinuousLinearMap.ext_ring
    exact inv_mul_cancel₀ h

theorem implicit_line {F : ℝ × ℝ → ℝ} {s t d : ℝ}
    (h : ContDiffAt ℝ 1 F (s,t))
    (hd : HasDerivAt (fun y => F (s,y)) d t) (hn : d ≠ 0) :
    ∃ f : ℝ → ℝ, f s = t ∧ ContDiffAt ℝ 1 f s ∧
      ∀ᶠ y in 𝓝 s, F (y,f y) = F (s,t) := by
  have hh := (h.differentiableAt one_ne_zero).hasFDerivAt
  have h1 : HasDerivAt (fun y => (s,y)) (0,1) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id' t)
  have h2 : HasDerivAt (fun y => F (s,y)) (fderiv ℝ F (s,t) (0,1)) t :=
    hh.comp_hasDerivAt t h1
  have hi : (fderiv ℝ F (s,t) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    apply invertible_line
    change fderiv ℝ F (s,t) (0,1) ≠ 0
    rwa [h2.unique hd]
  exact ⟨h.implicitFunction one_ne_zero hi,h.implicitFunction_apply_self one_ne_zero hi,
    h.contDiffAt_implicitFunction one_ne_zero hi,
    h.eventually_apply_implicitFunction one_ne_zero hi⟩

end StrongAdditivity.Bloch
