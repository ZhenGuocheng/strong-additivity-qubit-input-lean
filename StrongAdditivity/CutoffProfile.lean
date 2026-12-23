import StrongAdditivity.FourthGain
import StrongAdditivity.FullWindow
import StrongAdditivity.HalfProfile
import StrongAdditivity.FitErrors

/-! # From the Schur remainder to the integrated spectral estimate -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open scoped MatrixOrder ComplexOrder
open IntegralProbe

namespace GainMap.Fit
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {S : GainMap I} {Y D T Z : I → CMatrix A} {p r : ℝ} (h : S.Fit Y D T Z r)
    (hg : RelativeGram (combine S.K Y) (combine S.K D) (r/p^128))
    (hr : 0 < r) (hp : 0 < p) (hp' : p ≤ 1)
    (hy : tupleMass Y ≤ 2) (he : √(tupleMass (D-T)) ≤ √(Fintype.card I : ℝ)*p^128)

include h hg hr hp hp' hy he

theorem cutoff_profile :
    S.HalfBound Y D r ∧
      hsSq (logDiff (combine S.K Y) (combine S.K D - combine S.K Z)) ≤ 8*((Fintype.card I : ℝ)+8*r)*p^64 := by
  have hd : hsSq (combine S.K D - combine S.K Z) ≤ (√(Fintype.card I : ℝ)*p^128)^2 := by
    rw [← combine_sub]
    apply (S.combined_mass_le _).trans
    rw [mass_sub_symm]
    exact (Real.sqrt_le_iff.mp (h.distD.trans he)).2
  exact (Classical.choice (svd_exists (combine S.K Y))).half_relative hg h.selected.combined
    hr hp hp' ((S.combined_mass_le Y).trans hy) hd

theorem cutoff_area :
    |S.area Y D (p^32) (fullWindow p) - S.integratedTerm Y D (fullWindow p)| ≤
      2 * r^2 * p^48 * (2*fullWindow p) + 24 * p^4 * (2*(Fintype.card I : ℝ)+28*r) := by
  have hl := fullWindow_nonneg hp hp'
  have hw : S.Relative Y D (r/p^128) :=
    ⟨fun i => (h.d i).relax (le_div_self hr.le (pow_pos hp 128) (pow_le_one₀ hp.le hp')),hg⟩
  have ht : S.RightBound Y D r := ⟨fun i => (h.d i).right,h.right⟩
  have hi := profile_half hg h.d (h.cutoff_profile hg hr hp hp' hy he).1 hy hr hl
  rw [fullWindow_tail hp] at hi
  refine (abs_sub_le _ _ _).trans (add_le_add (area_comparison hl ?_) hi)
  intro t ht'
  have hx := (fullWindow_range hp (show |-t| ≤ fullWindow p by rwa [abs_neg])).2
  apply (flux_fourth hw ht (pow_pos hp 32) t).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (p^32)^2*r^2)) hy
    (tupleMass_nonneg _) (by positivity)).trans_eq
  field_simp

end GainMap.Fit

end StrongAdditivity
