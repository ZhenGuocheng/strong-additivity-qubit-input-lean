import StrongAdditivity.SpectralMinMax

/-! # Old and new eigenvalues under a positive rank-one increment -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]
  {X Y P Q T V W : CMatrix A} {a b s r δ μ : ℝ}

theorem trace_values (hx : X.IsHermitian) : ∑ i, hx.eigenvalues i = X.trace.re := by
  rw [← inFrame_trace hx.eigenvectorUnitary X,hermitian_frame hx]
  simp [Matrix.trace,realDiag,Complex.re_sum]

theorem entropy_values (hx : X.IsHermitian) : g X = ∑ i, phi (hx.eigenvalues i) := by
  rw [g,← inFrame_trace hx.eigenvectorUnitary,frame_cfc (hermitian_frame hx)]
  simp [Matrix.trace,realDiag,Complex.re_sum]

variable (hx : X.IsHermitian) (x : PureVector A)

theorem perturbed (hx : X.IsHermitian) (x : PureVector A) (s : ℝ) :
    (X+s • x.state.matrix).IsHermitian :=
  hx.add (x.state.pos.isHermitian.smul (show IsSelfAdjoint s from rfl))

def newValue (hx : X.IsHermitian) (x : PureVector A) (s : ℝ) (i : A) :=
  (perturbed hx x s).eigenvalues i

theorem eigen_shift (hs : 0 ≤ s) (i : A) :
    hx.eigenvalues i ≤ newValue hx x s i :=
  eigen_mono hx (perturbed hx x s) (le_add_of_nonneg_right
    (smul_nonneg hs x.state.pos.nonneg)) i

theorem sum_shifts (s : ℝ) :
    ∑ i, (newValue hx x s i - hx.eigenvalues i) = s := by
  simp only [newValue,Finset.sum_sub_distrib,trace_values,trace_add,trace_smul,
    x.state.trace_eq_one,Complex.real_smul,mul_one,Complex.add_re,Complex.ofReal_re]
  ring

theorem eigen_shift_bound (hs : 0 ≤ s) (i : A) :
    newValue hx x s i - hx.eigenvalues i ≤ s := by
  refine le_trans ?_ (sum_shifts hx x s).le
  exact Finset.single_le_sum (f := fun j => newValue hx x s j - hx.eigenvalues j)
    (fun j _ => sub_nonneg.mpr (eigen_shift hx x hs j)) (Finset.mem_univ i)

theorem newValue_limit (i : A) :
    Tendsto (fun t : ℝ => newValue hx x t i) (𝓝[>] 0) (𝓝 (hx.eigenvalues i)) := by
  have ht : Tendsto (fun t : ℝ => hx.eigenvalues i + t) (𝓝[>] (0:ℝ)) (𝓝 (hx.eigenvalues i)) :=
    by
      have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [add_zero] using! (tendsto_const_nhds (x := hx.eigenvalues i)).add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact eigen_shift hx x (le_of_lt ht) i
  · filter_upwards [self_mem_nhdsWithin] with t ht
    linarith only [eigen_shift_bound hx x (le_of_lt ht) i]

end StrongAdditivity.IntegralProbe
