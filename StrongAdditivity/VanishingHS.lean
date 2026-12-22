import StrongAdditivity.SequenceConjugation
import StrongAdditivity.PhaseComm

/-! # Hilbert–Schmidt limits after rounding and changing a common basis -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open DecayScale Filter Topology
open scoped Matrix.Norms.L2Operator
variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y Z V U D : SeqMat A}

/-- Hilbert–Schmidt error tending to zero, with variable matrix sizes. -/
def VanishingHS (X Y : SeqMat A) :=
  Tendsto (fun j => HS (X j - Y j)) atTop (𝓝 0)

omit [∀ j, DecidableEq (A j)] in
theorem DecayScale.Near.vanishing (h : s.Near X Y) : VanishingHS X Y :=
  DecayScale.Fast.tendsto h

namespace VanishingHS

omit [∀ j, DecidableEq (A j)] in
theorem symm (h : VanishingHS X Y) : VanishingHS Y X := by
  simpa only [VanishingHS,HS_sub_comm (Y _) (X _)] using h

omit [∀ j, DecidableEq (A j)] in
theorem trans (h : VanishingHS X Y) (g : VanishingHS Y Z) : VanishingHS X Z := by
  have hh := Tendsto.add h g
  rw [add_zero] at hh
  exact squeeze_zero (fun _ => HS_nonneg _) (fun j => HS_triangle _ (Y j) _) hh

omit [∀ j, DecidableEq (A j)] in
theorem add (h : VanishingHS X Y) (g : VanishingHS Z V) :
    VanishingHS (X+Z) (Y+V) := by
  have hh := Tendsto.add h g
  rw [add_zero] at hh
  apply squeeze_zero (fun _ => HS_nonneg _) _ hh
  intro j
  simp only [Pi.add_apply,add_sub_add_comm]
  exact HS_add _ _

omit [∀ j, DecidableEq (A j)] in
theorem smul (h : VanishingHS X Y) (z : ℂ) : VanishingHS (z • X) (z • Y) := by
  unfold VanishingHS at *
  simpa only [Pi.smul_apply,← smul_sub,HS_smul_complex,mul_zero] using h.const_mul ‖z‖

theorem frame (h : VanishingHS X Y) (hu : UnitarySeq U) :
    VanishingHS (seqConj (seqAdj U) X) (seqConj (seqAdj U) Y) := by
  unfold VanishingHS at *
  have he (j : ℕ) (Z : SeqMat A) :
      seqConj (seqAdj U) Z j = inFrame (hu.basis j) (Z j) := by
    rw [seqConj,seqAdj_adj]; rfl
  simpa only [he,← inFrame_sub,HS_sqrt,hsSq_frame] using h

end VanishingHS

theorem small_factor {f : ℕ → ℝ} {C : ℝ} (hD : ∀ j, HS (D j) ≤ C)
    (hb : ∀ᶠ j in atTop, ‖X j - Y j‖ ≤ f j) (hf : Tendsto f atTop (𝓝 0)) :
    VanishingHS (X*D) (Y*D) := by
  have hh := hf.mul_const C
  rw [zero_mul] at hh
  apply squeeze_zero' (Eventually.of_forall fun _ => HS_nonneg _) _ hh
  filter_upwards [hb] with j hj
  rw [Pi.mul_apply,Pi.mul_apply,← Matrix.sub_mul]
  exact (HS_mul_left _ _).trans (mul_le_mul hj (hD j) (HS_nonneg _) ((norm_nonneg _).trans hj))

end StrongAdditivity
