import StrongAdditivity.OptimalPinch
import StrongAdditivity.ScalarGrid

/-! # Scalar testing suffices for all binary block sizes -/

noncomputable section
namespace StrongAdditivity.Binary
open QIT Matrix
open scoped MatrixOrder ComplexOrder


variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]


theorem scalar_dominates {u : Price} (hu : ScalarBound u) (T : Grid A) :
    gain T ≤ u.cost T := by
  by_contra! he
  obtain ⟨L,B,h⟩ := positive_diagonal (u := u) (T := T) (sub_pos.mpr he)
  exact (hu.assembled L B).not_gt h

def diagMass (V : Side A) (i : Bit) : ℝ := ∑ a, (V (i,a) (i,a)).re
def cellMass (X : Matrix (Bit × A) (Bit × B) ℂ) (p : Cell) := hsSq (cell X p)
def localSum (X : Matrix (Bit × A) (Bit × B) ℂ) := ∑ p, G (cell X p)

omit [DecidableEq A] [DecidableEq B] in
theorem diagMass_gram (Y : Matrix (Bit × A) B ℂ) (i : Bit) :
    diagMass (Y * Yᴴ) i = hsSq (strip Y i) := (strip_diag Y i).symm

theorem scalar_square {u : Price} (hu : ScalarBound u) (X : Side A)
    {V : Side A} (hv : V.PosSemidef) :
    g (X * Xᴴ + V) - (localSum X + g V) ≤ u.charge (cellMass X) (diagMass V) := by
  let Y := CFC.sqrt V
  have hy : Y * Yᴴ = V := by
    rw [(nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ hv.nonneg
  have h := scalar_dominates hu (X,Y)
  rw [gain,G,wide_gram,localG,Price.cost] at h
  simp only [G,hy,← diagMass_gram] at h
  exact h

end StrongAdditivity.Binary
