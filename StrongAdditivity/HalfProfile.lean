import StrongAdditivity.HalfMoment
import StrongAdditivity.GainProfile

/-! # Extraction of the second moment from the continuous spectral profile -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace SVDBasis
open MeasureTheory
open scoped MatrixOrder ComplexOrder
variable {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    {V Z T : Matrix D F ℂ} {p r R : ℝ} (s : SVDBasis V)

theorem half_moment_integral (hg : RelativeGram V Z r) {b : ℝ} (hb : s.moment Z halfWeight ≤ b) (hR : 0 ≤ R) :
    |(∫ t in (-R)..R, s.moment Z fun z => shiftKernel (z-t)) -
      (hsSq (logDiff V Z)/2 + R * ip Z (logDiff V Z) + fullOffset R * hsSq Z)| ≤
      24 * Real.exp (-(R/4)) * b := by
  rw [s.moment_integral Z (f := fun z t => shiftKernel (z-t))
    (fun z => continuous_shiftKernel.comp (continuous_const.sub continuous_id))]
  have hh := s.moment_bound Z (kernel_integral_half hR)
  have he : (fun z : ℝ => z^2/2) = fun z : ℝ => (1/2) * z^2 :=
    funext fun z => by ring
  rw [s.moment_add,s.moment_add,he,s.moment_scale,s.moment_second hg,
    s.moment_scale,s.moment_const hg,s.moment_scale] at hh
  have h₁ : s.moment Z (fun z => z) = ip Z (logDiff V Z) := s.moment_first hg
  rw [h₁,show (1:ℝ)/2 * hsSq (logDiff V Z) = hsSq (logDiff V Z)/2 by ring] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hb (by positivity))

end SVDBasis

namespace GainMap
open MeasureTheory
open scoped MatrixOrder ComplexOrder
variable {I D F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] {S : GainMap I} {Y Z : I → Matrix D F ℂ} {r R c : ℝ}

omit [DecidableEq D] [DecidableEq F] in
theorem mixed_delta (S : GainMap I) (Y : I → Matrix D F ℂ) {X b d : ℝ} {x : I → ℝ}
    (hd : 0 ≤ d) (hX : |X| ≤ b) (hx : ∀ i, |x i| ≤ d * hsSq (Y i)) :
    |S.delta X x| ≤ b + d * tupleMass Y := by
  have h₁ : |∑ i, S.q i * x i| ≤ d * hsSq (combine S.K Y) := by
    have hm := sub_eq_zero.mp (S.delta_mass Y)
    rw [hm, Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul,abs_of_nonneg (S.weight_nonneg i),mul_left_comm d]
    exact mul_le_mul_of_nonneg_left (hx i) (S.weight_nonneg i)
  exact (abs_sub _ _).trans (add_le_add hX (h₁.trans
    (mul_le_mul_of_nonneg_left (S.combined_mass_le Y) hd)))

def HalfBound (S : GainMap I) (Y Z : I → Matrix D F ℂ) (r : ℝ) :=
  (Classical.choice (svd_exists (combine S.K Y))).moment (combine S.K Z)
    SVDBasis.halfWeight ≤ 2*(Fintype.card I : ℝ)+24*r


theorem kernelGap_half (hg : RelativeGram (combine S.K Y) (combine S.K Z) c)
    (ht : ∀ i, RelativeGram (Y i) (Z i) r) (hb : S.HalfBound Y Z r) (hy : tupleMass Y ≤ 2)
    (hr : 0 < r) (hR : 0 ≤ R) :
    |(∫ t in (-R)..R, S.kernelGap Y Z t) -
      (hsSq (S.residual Y Z) / 2 + ip (combine S.K (omegaBlocks Y Z)) (S.residual Y Z) +
       R * ip (combine S.K Z) (S.residual Y Z))| ≤
      24 * Real.exp (-(R/4)) * (2*(Fintype.card I : ℝ)+28*r) := by
  let V := combine S.K Y
  let T := combine S.K Z
  have h := S.mixed_delta Y (X := (∫ t in (-R)..R, kernelAverage V T t) -
    (hsSq (logDiff V T)/2 + R * ip T (logDiff V T) + fullOffset R * hsSq T))
    (x := fun i => (∫ t in (-R)..R, kernelAverage (Y i) (Z i) t) -
      (hsSq (logDiff (Y i) (Z i))/2 + R * ip (Z i) (logDiff (Y i) (Z i)) +
        fullOffset R * hsSq (Z i)))
    (d := 24 * Real.exp (-(R/4)) * (2*r)) (by positivity)
    ((Classical.choice (svd_exists V)).half_moment_integral hg hb hR)
    (fun i => ((Classical.choice (svd_exists (Y i))).half_moment_integral (ht i)
      ((Classical.choice (svd_exists (Y i))).half_regular (ht i) hr) hR).trans_eq
      (mul_assoc _ _ _).symm)
  dsimp only [V,T] at h
  rw [S.delta_sub,S.delta_add,S.delta_add,S.delta_mul,S.linear_pair,S.delta_mul,S.delta_mass] at h
  simp only [show ∀ x : ℝ, x/2 = (2:ℝ)⁻¹ * x from fun x => by ring] at h
  rw [S.delta_mul,S.quadratic_pair] at h
  unfold kernelGap
  rw [S.delta_integral (kernelAverage_continuous _ _) (fun i => kernelAverage_continuous _ _)]
  have hu := mul_le_mul_of_nonneg_left hy
    (by positivity : 0 ≤ 24 * Real.exp (-(R/4)) * (2*r))
  refine le_trans ?_ (h.trans ?_)
  · exact le_of_eq (congrArg abs (by ring))
  · linarith only [hu]

theorem profile_half (hg : RelativeGram (combine S.K Y) (combine S.K Z) c)
    (ht : ∀ i, RelativeGram (Y i) (Z i) r) (hb : S.HalfBound Y Z r) (hy : tupleMass Y ≤ 2)
    (hr : 0 < r) (hR : 0 ≤ R) :
    |(∫ t in (-R)..R, S.profile Y Z t) - S.integratedTerm Y Z R| ≤
      24 * Real.exp (-(R/4)) * (2*(Fintype.card I : ℝ)+28*r) := by
  unfold profile integratedTerm
  rw [intervalIntegral.integral_add (intervalIntegrable_const)
    ((S.kernelGap_continuous Y Z).intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul]
  convert kernelGap_half hg ht hb hy hr hR using 2
  ring


end GainMap

end StrongAdditivity
