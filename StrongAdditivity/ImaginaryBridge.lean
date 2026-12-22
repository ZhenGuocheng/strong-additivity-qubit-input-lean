import StrongAdditivity.FrequencyPolar
import StrongAdditivity.ProbeInvertible

/-! # Changes of coordinates by imaginary powers at a vertex -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Frequency
variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {X : SeqMat A}

theorem powers_root (h : ∀ j, IsUnit (X j)) (τ : ℕ → ℝ) :
    powers X τ * rootSeq X = rootSeq X * powers X τ :=
  funext fun j => power_root (IntegralProbe.gram_positive (h j)) (τ j)

theorem powers_map (h : ∀ j, IsUnit (X j)) (τ : ℕ → ℝ) :
    powers X τ * X = X * powers (seqAdj X) τ := by
  have he : powers X τ * polarSeq X = polarSeq X * powers (seqAdj X) τ := by
    rw [powers_polar X,seqConj,mul_assoc,(polar_unit X).left,mul_one]
  calc
    _ = powers X τ * (rootSeq X * polarSeq X) := by rw [polar_left]
    _ = _ := by rw [← mul_assoc,powers_root h,mul_assoc,he,← mul_assoc,polar_left]

theorem powers_add (X : SeqMat A) (τ σ : ℕ → ℝ) :
    powers X (τ+σ) = powers X τ * powers X σ :=
  funext fun j => flow_add (logLeft_herm (X j)) (τ j) (σ j)

theorem powers_zero (X : SeqMat A) : powers X 0 = 1 :=
  funext fun j => flow_zero (logLeft (X j))

theorem powers_cancel (X : SeqMat A) (τ : ℕ → ℝ) :
    powers X (-τ) * powers X τ = 1 := by
  rw [← powers_add,neg_add_cancel,powers_zero]

def imaginaryBridge (s : DecayScale) (h : ∀ j, IsUnit (X j)) (τ : ℕ → ℝ) : Bridge s X X where
  toWire := ⟨powers X τ,powers (seqAdj X) τ,(powers_unit _ _).poly s,(powers_unit _ _).poly s,
    powers_map h τ⟩
  back := ⟨powers X (-τ),powers (seqAdj X) (-τ),(powers_unit _ _).poly s,
    (powers_unit _ _).poly s,powers_map h (-τ)⟩
  cancel := by
    apply Wire.ext <;> simp only [Wire.comp,Wire.id,← powers_add,add_neg_cancel,powers_zero]
  reverse := by
    apply Wire.ext <;> simp only [Wire.comp,Wire.id,powers_cancel]

end StrongAdditivity
