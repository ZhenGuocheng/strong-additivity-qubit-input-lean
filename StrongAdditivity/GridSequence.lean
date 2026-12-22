import StrongAdditivity.GridSelect
import StrongAdditivity.PinchingSequence

/-! # Uniform translations for finite families in varying dimensions -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open MeasureTheory Filter Set DecayScale
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {I : Type} [Fintype I] {s : DecayScale} {X : I → SeqMat A} {H : SeqMat A}
    {U : (j : ℕ) → BasisU (A j)} {d : (j : ℕ) → A j → ℝ}
    {δ : ℕ → ℝ} {q : ℕ → ℝ → ℤ → ℝ}

def gridSequence (U : (j : ℕ) → BasisU (A j)) (d : (j : ℕ) → A j → ℝ)
    (δ : ℕ → ℝ) (q : ℕ → ℝ → ℤ → ℝ) (t : ℕ → ℝ) : SeqPinch A :=
  fun j => grid (U j) (d j) (δ j) (q j) (t j)

theorem fast_grid (h : ∀ i, s.Fast (fun j =>
    ∫ t, gridError (U j) (d j) (δ j) (q j) (X i j) t ∂offsetLaw)) :
    ∃ t : ℕ → ℝ, (∀ j, t j ∈ Ico 0 1) ∧
      ∀ i, s.Near (X i) ((gridSequence U d δ q t).pin (X i)) := by
  choose t ht he using fun j => grid_select (U j) (d j) (δ j) (q j) (fun i => X i j)
  refine ⟨t,ht,fun i => ?_⟩
  apply Fast.of_sq
  apply (Fast.sum h).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  exact he j i

theorem log_grid (q : ℕ → ℝ → ℤ → ℝ) (hδ : ∀ j, 0 < δ j) (hd : ∀ j, δ j ≤ 1)
    (hi : s.Moderate (fun j => (δ j)⁻¹))
    (hb : ∀ i, s.HSBound (X i))
    (he : ∀ i, s.Fast (fun j => logEnergy (U j) (d j) (X i j))) :
    ∃ t : ℕ → ℝ, (∀ j, t j ∈ Ico 0 1) ∧
      ∀ i, s.Near (X i) ((gridSequence U d δ q t).pin (X i)) := by
  apply fast_grid
  intro i
  apply (hi.mul_fast (Moderate.mul_fast (hb i) (he i).sqrt)).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  exact grid_log_bound (hδ j) (hd j) _ _ _ _

theorem comm_grid (q : ℕ → ℝ → ℤ → ℝ) (hδ : ∀ j, 0 < δ j)
    (hi : s.Moderate (fun j => (δ j)⁻¹))
    (hb : ∀ i, s.HSBound (X i)) (hd : ∀ j, inFrame (U j) (H j) = realDiag (d j))
    (he : ∀ i, s.Near (H * X i) (X i * H)) :
    ∃ t : ℕ → ℝ, (∀ j, t j ∈ Ico 0 1) ∧
      ∀ i, s.Near (X i) ((gridSequence U d δ q t).pin (X i)) := by
  apply fast_grid
  intro i
  apply (hi.mul_fast (Moderate.mul_fast (hb i) (he i))).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  exact grid_comm_bound (hδ j) (hd j) _ _

end StrongAdditivity
