import StrongAdditivity.EigenShift
import StrongAdditivity.RankUpdate

/-! # Counting the eigenvalue emerging from zero -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]
  {X Y P Q T V W : CMatrix A} {a b s r δ μ : ℝ}

def liveSet (hx : X.IsHermitian) := Finset.univ.filter (fun i => hx.eigenvalues i ≠ 0)

theorem live_card (hx : X.IsHermitian) : (liveSet hx).card = X.rank := by
  rw [hx.rank_eq_card_non_zero_eigs,liveSet,Fintype.card_subtype]

theorem live_mono (hx : 0 ≤ X) (hy : 0 ≤ Y) (h : X ≤ Y) :
    liveSet (nonneg_iff_posSemidef.mp hx).isHermitian ⊆
      liveSet (nonneg_iff_posSemidef.mp hy).isHermitian := by
  intro i hi
  have h₁ := (nonneg_iff_posSemidef.mp hx).eigenvalues_nonneg i
  have h₂ := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ((h₁.lt_of_ne (Ne.symm h₂)).trans_le (eigen_mono _ _ h i)).ne'⟩

theorem perturbed_pos (hx : 0 ≤ X) (x : PureVector A) (hs : 0 ≤ s) :
    0 ≤ X+s • x.state.matrix := add_nonneg hx (smul_nonneg hs x.state.pos.nonneg)

def added (hx : X.IsHermitian) (x : PureVector A) (s : ℝ) :=
  liveSet (perturbed hx x s) \ liveSet hx

variable (hx : 0 ≤ X) (x : PureVector A)

theorem added_card (hs : 0 ≤ s) :
    (added (nonneg_iff_posSemidef.mp hx).isHermitian x s).card + X.rank = (X+s • x.state.matrix).rank := by
  have h := live_mono hx (perturbed_pos hx x hs)
    (le_add_of_nonneg_right (smul_nonneg hs x.state.pos.nonneg))
  rw [added, ← live_card (nonneg_iff_posSemidef.mp hx).isHermitian, ← live_card (perturbed (nonneg_iff_posSemidef.mp hx).isHermitian x s)]
  exact Finset.card_sdiff_add_card_eq_card h

theorem added_unique (hs : 0 ≤ s) : (added (nonneg_iff_posSemidef.mp hx).isHermitian x s).card ≤ 1 := by
  have hh := added_card hx x hs
  have hu := rank_update_le X x.state.matrix s
  have hk := x.state_matrix_rank_le_one
  omega

theorem added_empty (hs : 0 < s) (h : added (nonneg_iff_posSemidef.mp hx).isHermitian x s = ∅) :
    trPair x.state.matrix (kerPart X) = 0 := by
  by_contra hn
  have hr := strict_update hx x.state.pos.nonneg hs hn
  have hh := added_card hx x hs.le
  rw [h,Finset.card_empty] at hh
  omega

theorem added_bounds (hs : 0 ≤ s) {i : A} (hi : i ∈ added (nonneg_iff_posSemidef.mp hx).isHermitian x s) :
    0 < newValue (nonneg_iff_posSemidef.mp hx).isHermitian x s i ∧ newValue (nonneg_iff_posSemidef.mp hx).isHermitian x s i ≤ s := by
  have hn := Finset.mem_sdiff.mp hi
  have hz : (nonneg_iff_posSemidef.mp hx).isHermitian.eigenvalues i = 0 := by simpa [liveSet] using hn.2
  have hp : 0 ≤ newValue (nonneg_iff_posSemidef.mp hx).isHermitian x s i :=
    (nonneg_iff_posSemidef.mp (perturbed_pos hx x hs)).eigenvalues_nonneg i
  have hh : newValue (nonneg_iff_posSemidef.mp hx).isHermitian x s i ≠ 0 := (Finset.mem_filter.mp hn.1).2
  exact ⟨hp.lt_of_ne hh.symm,by simpa [hz] using eigen_shift_bound (nonneg_iff_posSemidef.mp hx).isHermitian x hs i⟩

end StrongAdditivity.IntegralProbe
