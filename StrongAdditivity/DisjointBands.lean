import StrongAdditivity.SchurSeries
import StrongAdditivity.BandPressure
import StrongAdditivity.Polar

/-! # Partition by disjoint spectral bands of ratio five quarters -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {A : Type} [Fintype A] [DecidableEq A]

theorem cut_partition (U : BasisU A) (j : A → ℤ) :
    ∑ k ∈ Finset.univ.image j, cut U (Finset.univ.filter (fun i => j i = k)) = 1 := by
  let s := Finset.univ.image j
  let p := fun k => Finset.univ.filter (fun i => j i = k)
  have he : inFrame U (∑ k ∈ s, cut U (p k)) =
      realDiag (fun i => ∑ k ∈ s, if i ∈ p k then (1 : ℝ) else 0) := by
    have hs : inFrame U (∑ k ∈ s, cut U (p k)) = ∑ k ∈ s, inFrame U (cut U (p k)) := by
      simp only [inFrame, Matrix.mul_sum, Matrix.sum_mul]
    rw [hs]
    simp_rw [frame_cut]
    ext i k
    by_cases hik : i = k
    · subst k
      simp only [Matrix.sum_apply, realDiag, Matrix.diagonal_apply_eq, Complex.ofReal_sum]
    · simp [Matrix.sum_apply, realDiag, hik]
  apply inFrame_inj U
  rw [he, inFrame_one, ← realDiag_one A]
  congr 1
  ext i
  have hi : j i ∈ s := Finset.mem_image_of_mem j (Finset.mem_univ i)
  simp [p,hi]

theorem partition_bands (U : BasisU A) (d : A → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ (s : Finset ℤ) (p : ℤ → Finset A), (∑ k ∈ s, cut U (p k)) = 1 ∧
    ∀ k, InBand d (4/5) (edge k) (p k) := by
  choose j hj using fun i => exists_mem_Ico_zpow (hd i) (by norm_num : (1:ℝ) < 5/4)
  refine ⟨_,_,cut_partition U j,?_⟩
  intro k i hi
  obtain rfl := (Finset.mem_filter.mp hi).2
  obtain ⟨hl,hr⟩ := hj i
  rw [zpow_add₀ (by norm_num : (5/4:ℝ) ≠ 0),zpow_one] at hr
  exact ⟨hl,by unfold edge; linarith⟩

end StrongAdditivity.IntegralProbe
