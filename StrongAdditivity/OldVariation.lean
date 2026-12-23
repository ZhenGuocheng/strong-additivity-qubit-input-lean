import StrongAdditivity.EigenShift
import StrongAdditivity.TraceDerivative

/-! # Contribution of the old positive eigenvalues -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]
  {X Y P Q T V W : CMatrix A} {a b s r δ μ : ℝ}

open Set

theorem bounded_factor {f g : ℝ → ℝ}
    (hf : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ f t ∧ f t ≤ 1)
    (hg : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => f t * g t) (𝓝[>] 0) (𝓝 0) := by
  have hl : Tendsto (fun t => |g t|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [abs_zero] using! hg.abs
  have hm : ∀ᶠ t in 𝓝[>] (0:ℝ), -|g t| ≤ f t * g t ∧ f t * g t ≤ |g t| := by
    filter_upwards [hf] with t ht
    apply abs_le.mp
    rw [abs_mul,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  have hn : Tendsto (fun t => -|g t|) (𝓝[>] 0) (𝓝 0) := by simpa using! hl.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hn hl
    (hm.mono fun _ h => h.1) (hm.mono fun _ h => h.2)

theorem old_eigen_limit (hx : X.IsHermitian) (x : PureVector A) {i : A}
    (hi : 0 < hx.eigenvalues i) :
    Tendsto (fun t : ℝ => (phi (newValue hx x t i) - phi (hx.eigenvalues i)) /
      (t * Real.log t)) (𝓝[>] 0) (𝓝 0) := by
  let f (t : ℝ) := (newValue hx x t i - hx.eigenvalues i) / t
  have hf : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ f t ∧ f t ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    exact ⟨div_nonneg (sub_nonneg.mpr (eigen_shift hx x hp.le i)) hp.le,
      (div_le_one hp).mpr (eigen_shift_bound hx x hp.le i)⟩
  have hc := continuousAt_dslope_same.mpr (deriv_phi hi).differentiableAt
  have hd := hc.tendsto.comp (newValue_limit hx x i)
  have hg := hd.div_atBot Real.tendsto_log_nhdsGT_zero
  refine (bounded_factor hf hg).congr' (Eventually.of_forall fun t => ?_)
  unfold f
  have he := sub_smul_dslope phi (hx.eigenvalues i) (newValue hx x t i)
  rw [smul_eq_mul] at he
  rw [Function.comp_apply,div_mul_div_comm,he]

end StrongAdditivity.IntegralProbe
