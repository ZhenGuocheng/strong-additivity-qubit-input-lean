import StrongAdditivity.SchurScalar
import StrongAdditivity.KernelMass

/-! # The unique eigenvalue at the kernel and its remainder -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]
  {X Y P Q T V W : CMatrix A} {a b s r δ μ : ℝ}

theorem eigenmatrix (hx : X.IsHermitian) (i : A) :
    ∃ V : CMatrix A, V ≠ 0 ∧ X * V = hx.eigenvalues i • V := by
  refine ⟨cut hx.eigenvectorUnitary {i}, ?_, ?_⟩
  · intro hz
    have h := cut_rank hx.eigenvectorUnitary {i}
    rw [hz,Matrix.rank_zero,Finset.card_singleton] at h
    exact zero_ne_one h
  · apply inFrame_inj hx.eigenvectorUnitary
    rw [inFrame_mul,hermitian_frame hx,frame_cut,inFrame_smul,frame_cut,
      realDiag_mul,realDiag_smul]
    congr 1
    funext j
    by_cases h : j = i <;> simp [h]

def emerging (h : X.IsHermitian) (x : PureVector A) (s : ℝ) :=
  ∑ i ∈ added h x s, newValue h x s i

theorem added_cases (hx : 0 ≤ X) (h : X.IsHermitian) (x : PureVector A) (hs : 0 ≤ s) :
    added h x s = ∅ ∨ ∃ i, added h x s = {i} := by
  have hu : (added h x s).card ≤ 1 := added_unique hx x hs
  rw [← Finset.card_eq_zero,← Finset.card_eq_one]
  omega

/-- The parameter s is the mass of the rank-one increment. -/
theorem emerging_bounds (hx : 0 ≤ X) (h : X.IsHermitian) (x : PureVector A)
    (h₀ : 0 < δ) (hδ : δ ≤ 1) (hg : δ • activePart X ≤ X) (hs : 0 < s)
    (ht : s ≤ δ/2) :
    0 ≤ s * trPair x.state.matrix (kerPart X) - emerging h x s ∧
    s * trPair x.state.matrix (kerPart X) - emerging h x s ≤ s^2 * (δ/2)⁻¹ := by
  by_cases hu : kerPart X *ᵥ x.amp = 0
  · have hz := (no_added_iff hx h x hs).mpr hu
    rw [← projection_mass h x,(mass_zero_iff _).mpr hu,emerging,hz,Finset.sum_empty,
      mul_zero,sub_zero]
    exact ⟨le_rfl,by positivity⟩
  obtain ⟨i,hi⟩ := (added_cases hx h x hs.le).resolve_left (mt (no_added_iff hx h x hs).mp hu)
  have hm : i ∈ added h x s := by simp [hi]
  obtain ⟨hp,hb⟩ := added_bounds hx x hs.le hm
  obtain ⟨V,hv,he⟩ := eigenmatrix (perturbed h x s) i
  rw [emerging,hi,Finset.sum_singleton]
  exact eigen_remainder h x hs.le h₀ hδ hg hp (hb.trans ht) hv he

end StrongAdditivity.IntegralProbe
