import StrongAdditivity.GramRepair
import StrongAdditivity.SquareRootLift
import StrongAdditivity.PolarFloor

/-! # Realizing the repaired comparisons without changing the block size -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq A]
    {Y : I → CMatrix A} {U : I → BasisU A} {t b δ : ℝ}

def rowG (Y : I → CMatrix A) (i : I) := Y i * (Y i)ᴴ

def colG (Y : I → CMatrix A) (i : I) := (Y i)ᴴ * Y i

omit [Fintype I] [DecidableEq A] in
theorem rowG_pos (Y : I → CMatrix A) (i : I) : 0 ≤ rowG Y i :=
  (posSemidef_self_mul_conjTranspose _).nonneg

omit [Fintype I] [DecidableEq A] in
theorem colG_pos (Y : I → CMatrix A) (i : I) : 0 ≤ colG Y i :=
  (posSemidef_conjTranspose_mul_self _).nonneg

omit [Fintype I] in
theorem polar_tuple (Y : I → CMatrix A) :
    ∃ U : I → BasisU A, (∀ i, Y i = polarLift (rowG Y i) (U i)) ∧
      ∀ i, inFrame (U i) (rowG Y i) = colG Y i := by
  choose U hu using fun i => polar_form (Y i)
  have he (i) : Y i = polarLift (rowG Y i) (U i) := hu i
  refine ⟨U,he,fun i => ?_⟩
  exact (polarLift_right (rowG_pos Y i) (U i)).symm.trans
    (congrArg (fun M => Mᴴ*M) (he i).symm)

def ComparableGrams (r c : I → I) (t : ℝ) (Y : I → CMatrix A) :=
  (∀ i, t • rowG Y (r i) ≤ rowG Y i) ∧ (∀ i, t • colG Y (c i) ≤ colG Y i)

theorem repair_blocks {r c : I → I} (ht : 0 ≤ t) (ht' : 2*t ≤ 1/2) (hb : 0 ≤ b)
    (hy : GramFloor δ Y)
    (hr : ∀ i, excess (rowG Y i) (rowG Y (r i)) t ≤ b)
    (hc : ∀ i, excess (colG Y i) (colG Y (c i)) t ≤ b) :
    ∃ W : I → CMatrix A, GramFloor δ W ∧ ComparableGrams r c t W ∧
      (∀ i, hsSq (W i - Y i) ≤ 4*b) ∧
      (∀ i, rowG Y i ≤ rowG W i ∧ colG Y i ≤ colG W i) ∧
      ∀ i, hsSq (W i) ≤ hsSq (Y i) + 4*b := by
  obtain ⟨U,he,hu⟩ := polar_tuple Y
  obtain ⟨Z,hz,h₁,h₂⟩ := gram_repair (rowG_pos Y) (colG_pos Y) hu ht ht' hb hr hc
  let W := fun i => polarLift (rowG Y i + Z i) (U i)
  have hl (i) : rowG W i = rowG Y i + Z i :=
    polarLift_left (add_nonneg (rowG_pos Y i) (hz i).1) (U i)
  have hk (i) : colG W i = inFrame (U i) (rowG Y i + Z i) :=
    polarLift_right (add_nonneg (rowG_pos Y i) (hz i).1) (U i)
  have hm (i) : rowG Y i ≤ rowG W i ∧ colG Y i ≤ colG W i := by
    rw [hl,hk,← hu]
    exact ⟨le_add_of_nonneg_right (hz i).1, inFrame_mono _ (le_add_of_nonneg_right (hz i).1)⟩
  refine ⟨W, fun i => ⟨(hy i).1.trans (hm i).1, (hy i).2.trans (hm i).2⟩, ⟨?_,?_⟩,?_,hm,?_⟩
  · intro i
    rw [hl,hl]
    exact h₁ i
  · intro i
    rw [hk,hk]
    exact h₂ i
  · intro i
    have h := polarLift_cost (rowG_pos Y i) (hz i).1 (U i)
    rw [← he i] at h
    exact h.trans (hz i).2
  · intro i
    change (rowG W i).trace.re ≤ (rowG Y i).trace.re + _
    rw [hl,Matrix.trace_add,Complex.add_re]
    exact add_le_add le_rfl (hz i).2

end StrongAdditivity
