import StrongAdditivity.ProbeInvertible
import StrongAdditivity.SampleBlocks

/-! # A stage-dependent Gram floor for a finite tuple of invertible blocks -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Matrix.Norms.L2Operator
variable {I A : Type} [Fintype I] [Nonempty I] [Fintype A] [DecidableEq A] [Nonempty A]

theorem positive_floor {X : CMatrix A} (h : X.PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ δ • (1 : CMatrix A) ≤ X := by
  obtain ⟨δ,hd,he⟩ := (CFC.exists_pos_algebraMap_le_iff X h.isHermitian.isSelfAdjoint).mpr
    (fun _ hx => h.isStrictlyPositive.spectrum_pos hx)
  exact ⟨δ,hd,by rwa [Algebra.algebraMap_eq_smul_one] at he⟩

theorem floor_exists {Y : I → CMatrix A} (hy : ∀ i, IsUnit (Y i)) :
    ∃ δ : ℝ, 0 < δ ∧ GramFloor δ Y := by
  have ht (i) : ∃ δ : ℝ, 0 < δ ∧ δ • (1 : CMatrix A) ≤ Y i * (Y i)ᴴ ∧
      δ • (1 : CMatrix A) ≤ (Y i)ᴴ * Y i := by
    obtain ⟨a,ha,hl⟩ := positive_floor (gram_positive (hy i))
    have hx : IsUnit (Y i)ᴴ := (hy i).star
    obtain ⟨b,hb,hr⟩ := positive_floor (gram_positive hx)
    rw [conjTranspose_conjTranspose] at hr
    exact ⟨min a b,lt_min ha hb,
      (smul_le_smul_of_nonneg_right (min_le_left _ _) zero_le_one).trans hl,
      (smul_le_smul_of_nonneg_right (min_le_right _ _) zero_le_one).trans hr⟩
  choose d hd hl hr using ht
  obtain ⟨l,_,hmin⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  refine ⟨d l,hd l,fun i => ?_⟩
  have he := smul_le_smul_of_nonneg_right (hmin i (Finset.mem_univ i))
    (zero_le_one : (0 : CMatrix A) ≤ 1)
  exact ⟨he.trans (hl i),he.trans (hr i)⟩

end StrongAdditivity.IntegralProbe
