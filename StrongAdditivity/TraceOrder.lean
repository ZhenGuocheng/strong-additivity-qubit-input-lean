import StrongAdditivity.ThinFactor
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order

/-! # The real trace pairing and the order of inverses -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def trPair (X Y : CMatrix A) := (X * Y).trace.re

omit [DecidableEq A] in
theorem trPair_comm (X Y : CMatrix A) : trPair X Y = trPair Y X := by
  rw [trPair, trPair, Matrix.trace_mul_comm]

omit [DecidableEq A] in
theorem trPair_add (X Y Z : CMatrix A) : trPair X (Y + Z) = trPair X Y + trPair X Z := by
  simp [trPair, Matrix.mul_add]

omit [DecidableEq A] in
theorem trPair_sub (X Y Z : CMatrix A) : trPair X (Y - Z) = trPair X Y - trPair X Z := by
  simp [trPair, Matrix.mul_sub]

omit [DecidableEq A] in
theorem trPair_smul (X Y : CMatrix A) (s : ℝ) : trPair X (s • Y) = s * trPair X Y := by
  simp [trPair, Matrix.mul_smul]

theorem trPair_nonneg {X Y : CMatrix A} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    0 ≤ trPair X Y := by
  let S := CFC.sqrt Y
  have hs : S.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have he : S * S = Y := CFC.sqrt_mul_sqrt_self _ hy
  have hp := ((nonneg_iff_posSemidef.mp hx).conjTranspose_mul_mul_same S).trace_nonneg
  rw [hs.eq, Matrix.trace_mul_cycle, he, Matrix.trace_mul_comm] at hp
  exact hp.1

theorem trPair_mono {X Y Z : CMatrix A} (hx : 0 ≤ X) (hy : Y ≤ Z) :
    trPair X Y ≤ trPair X Z := by
  rw [← sub_nonneg, ← trPair_sub]
  exact trPair_nonneg hx (sub_nonneg.mpr hy)

omit [DecidableEq A] [DecidableEq B] in
theorem conj_mono {X Y : CMatrix A} (h : X ≤ Y) (R : Matrix A B ℂ) :
    Rᴴ * X * R ≤ Rᴴ * Y * R := by
  apply sub_nonneg.mp
  simpa only [Matrix.mul_sub, Matrix.sub_mul] using
    ((Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).conjTranspose_mul_mul_same R).nonneg

omit [DecidableEq A] [DecidableEq B] in
theorem conj_mono' {X Y : CMatrix A} (h : X ≤ Y) (R : Matrix B A ℂ) :
    R * X * Rᴴ ≤ R * Y * Rᴴ := by
  simpa only [Matrix.conjTranspose_conjTranspose] using conj_mono h Rᴴ

theorem pd_mul_inv {X : CMatrix A} (hx : X.PosDef) : X * X⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hx.isUnit)

theorem pd_inv_mul {X : CMatrix A} (hx : X.PosDef) : X⁻¹ * X = 1 :=
  mul_eq_one_comm.mp (pd_mul_inv hx)

theorem inv_gap {X Y : CMatrix A} (hx : X.PosDef) (hy : Y.PosDef) :
    Y⁻¹ * (Y - X) * Y⁻¹ ≤ X⁻¹ - Y⁻¹ := by
  have hp := (hx.posSemidef.conjTranspose_mul_mul_same (X⁻¹ - Y⁻¹)).nonneg
  rw [Matrix.conjTranspose_sub, hx.inv.isHermitian.eq, hy.inv.isHermitian.eq,
    Matrix.sub_mul, pd_inv_mul hx, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc, pd_mul_inv hx, Matrix.mul_one] at hp
  rw [Matrix.mul_sub, pd_inv_mul hy, Matrix.sub_mul, Matrix.one_mul]
  exact sub_nonneg.mp (by convert hp using 1)

theorem pd_inv_antitone {X Y : CMatrix A} (hx : X.PosDef) (hy : Y.PosDef) (h : X ≤ Y) :
    Y⁻¹ ≤ X⁻¹ := by
  apply sub_nonneg.mp
  refine le_trans ?_ (inv_gap hx hy)
  simpa only [hy.inv.isHermitian.eq] using
    ((nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).conjTranspose_mul_mul_same Y⁻¹).nonneg

end StrongAdditivity
