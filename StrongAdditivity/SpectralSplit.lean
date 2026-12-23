import StrongAdditivity.EmergingValue
import StrongAdditivity.OldVariation

/-! # Splitting the entropy into old and emerging spectra -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]
  {X Y P Q T V W : CMatrix A} {a b s r δ μ : ℝ}

theorem live_entropy (h : X.IsHermitian) :
    g X = ∑ i ∈ liveSet h, phi (h.eigenvalues i) := by
  rw [entropy_values h]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro i _ hi
  have hz : h.eigenvalues i = 0 := by simpa [liveSet] using hi
  rw [hz,phi_zero]

theorem split_entropy (hx : 0 ≤ X) (h : X.IsHermitian) (x : PureVector A) (hs : 0 ≤ s) :
    g (X+s • x.state.matrix) - g X =
      ∑ i ∈ liveSet h, (phi (newValue h x s i)-phi (h.eigenvalues i)) +
        phi (emerging h x s) := by
  have hh : liveSet h ⊆ liveSet (perturbed h x s) := live_mono hx (perturbed_pos hx x hs)
    (le_add_of_nonneg_right (smul_nonneg hs x.state.pos.nonneg))
  have he : ∑ i ∈ added h x s, phi (newValue h x s i) = phi (emerging h x s) := by
    rcases added_cases hx h x hs with h₁|⟨i,h₁⟩ <;> simp [emerging,h₁]
  rw [live_entropy h,live_entropy (perturbed h x s),← he,Finset.sum_sub_distrib,added]
  have hf := Finset.sum_sdiff hh (f := fun i => phi (newValue h x s i))
  unfold newValue at *
  linarith only [hf]

theorem live_limit (hx : 0 ≤ X) (h : X.IsHermitian) (x : PureVector A) :
    Tendsto (fun t : ℝ => ∑ i ∈ liveSet h,
      (phi (newValue h x t i)-phi (h.eigenvalues i)) / (t * Real.log t))
      (𝓝[>] 0) (𝓝 0) := by
  have ht (i : A) (hi : i ∈ liveSet h) : 0 < h.eigenvalues i :=
    ((nonneg_iff_posSemidef.mp hx).eigenvalues_nonneg i).lt_of_ne
      (Ne.symm (Finset.mem_filter.mp hi).2)
  simpa only [Finset.sum_const_zero] using!
    tendsto_finsetSum (liveSet h) (fun i hi => old_eigen_limit h x (ht i hi))

end StrongAdditivity.IntegralProbe
