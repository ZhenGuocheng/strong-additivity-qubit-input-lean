import StrongAdditivity.Compatible
import StrongAdditivity.FiniteGrowth
import StrongAdditivity.Probe

/-! # Relative Gram estimates for the action of an intertwining pair -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X : SeqMat A}

theorem Wire.relative (P : Wire s X X) (j : ℕ) {r : ℝ}
    (hl : ‖P.L j‖ ≤ r) (hr : ‖P.R j‖ ≤ r) :
    RelativeGram (X j) (P.L j * X j) (r^2) := by
  have he : P.L j * X j = X j * P.R j := congrFun P.map j
  constructor
  · rw [he,Matrix.conjTranspose_mul]
    have h := conj_mono' ((gram_interchange _ (sq_nonneg r)).mpr (op_square hr)) (X j)
    rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at h
    simpa only [Matrix.mul_assoc] using h
  · rw [Matrix.conjTranspose_mul]
    have h := conj_mono (op_square hl) (X j)
    rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at h
    simpa only [Matrix.mul_assoc] using h

namespace Regulation.Samples

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}

def UniformBound (P : w.Family) (r : ℕ → ℝ) :=
  ∀ j i, ‖(P i).L j‖ ≤ r j ∧ ‖(P i).R j‖ ≤ r j

theorem family_bound (P : w.Family) :
    ∃ r : ℕ → ℝ, w.scale.Moderate r ∧ (∀ j, 1 ≤ r j) ∧ UniformBound P r := by
  obtain ⟨r,hr,hb,hu⟩ := DecayScale.Moderate.uniform
    (f := fun i j => ‖(P i).L j‖ + ‖(P i).R j‖)
    (s := w.scale) (fun i => DecayScale.Moderate.add (P i).left (P i).right)
  exact ⟨r,hr,hb,fun j i =>
    ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans (hu j i),
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hu j i)⟩⟩

theorem family_bounds (P Q : w.Family) :
    ∃ r : ℕ → ℝ, w.scale.Moderate r ∧ (∀ j, 1 ≤ r j) ∧ UniformBound P r ∧ UniformBound Q r := by
  obtain ⟨r,hr,hb,hp⟩ := family_bound P
  obtain ⟨t,ht,hc,hq⟩ := family_bound Q
  have h₁ (j) : r j ≤ r j + t j := le_add_of_nonneg_right (zero_le_one.trans (hc _))
  have h₂ (j) : t j ≤ r j + t j := le_add_of_nonneg_left (zero_le_one.trans (hb _))
  exact ⟨_,hr.add ht,fun j => (hb j).trans (h₁ j),
    fun j i => ⟨(hp j i).1.trans (h₁ j),(hp j i).2.trans (h₁ j)⟩,
    fun j i => ⟨(hq j i).1.trans (h₂ j),(hq j i).2.trans (h₂ j)⟩⟩

end Regulation.Samples
end StrongAdditivity
