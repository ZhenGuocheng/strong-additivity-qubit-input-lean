import StrongAdditivity.FitMass
import StrongAdditivity.FitErrors
import StrongAdditivity.MatrixErrors
import StrongAdditivity.CutWindow

/-! # Uniform estimates along arbitrary sequences of components -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Filter Topology

variable {I : Type} [Fintype I] [DecidableEq I] {A : ℕ → Type}
  [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] {s : DecayScale} {p c : ℕ → ℝ}
  {S : ℕ → GainMap I} {Y D T Z : (j : ℕ) → I → CMatrix (A j)}

structure Comparison (s : DecayScale) (p c : ℕ → ℝ) (S : ℕ → GainMap I)
    (Y D T Z : (j : ℕ) → I → CMatrix (A j)) : Prop where
  pos : ∀ j, 0 < p j
  small : ∀ j, p j ≤ 1
  fast : s.Fast p
  window : s.Moderate (fun j => StrongAdditivity.window (p j))
  reg : s.Moderate c
  reg_pos : ∀ j, 0 < c j
  fit : ∀ j, (S j).Fit (Y j) (D j) (T j) (Z j) (c j)
  size : ∀ j, tupleMass (Y j) ≤ 2
  dimB : s.Moderate (fun j => (Fintype.card (S j).B : ℝ))
  dimE : s.Moderate (fun j => (Fintype.card (S j).E : ℝ))
  factor : s.Moderate (fun j => (S j).factor)
  right : s.Moderate (fun j => HS ((S j).rightLog (Y j) (D j)))
  close : ∀ᶠ j in atTop, √(tupleMass (D j - T j)) ≤ p j ^ 128

namespace Comparison
variable (h : Comparison s p c S Y D T Z)
include h

theorem mY : s.Moderate (fun j => tupleMass (Y j)) :=
  (DecayScale.Moderate.const s 2).of_bound (Eventually.of_forall fun j =>
    (abs_of_nonneg (tupleMass_nonneg _)).trans_le (h.size j))

theorem mZ : s.Moderate (fun j => tupleMass (Z j)) :=
  (h.reg.mul h.mY).of_bound (Eventually.of_forall fun j =>
    (abs_of_nonneg (tupleMass_nonneg _)).trans_le (relative_mass (h.fit j).selected.block))

theorem mD : s.Moderate (fun j => tupleMass (D j)) :=
  (h.reg.mul h.mY).of_bound (Eventually.of_forall fun j =>
    (abs_of_nonneg (tupleMass_nonneg _)).trans_le (relative_mass (h.fit j).d))

theorem mOmega : s.Moderate (fun j => tupleMass (omegaBlocks (Y j) (D j))) :=
  (((DecayScale.Moderate.const s 16).mul h.reg).mul h.mY).of_bound (Eventually.of_forall fun j =>
    (abs_of_nonneg (tupleMass_nonneg _)).trans_le (omega_mass (h.fit j).d (h.reg_pos j)))

theorem mResidual : s.Moderate (fun j => HS ((S j).residual (Y j) (Z j))) := by
  have he := (((DecayScale.Moderate.const s 16).mul h.reg).mul h.mY).sqrt
  exact (he.add he).of_bound (Eventually.of_forall fun j =>
    (abs_of_nonneg (HS_nonneg _)).trans_le
      (GainMap.residual_le (h.fit j).selected (h.reg_pos j)))

theorem mCenter {d : ℕ → ℝ} (hd : s.Moderate d) :
    s.Moderate (fun j => centerFactor I (d j) (tupleMass (Y j)) (4 * c j)) := by
  have hT := (DecayScale.Moderate.const s ((Fintype.card I : ℝ)^2)).mul
    (h.mY.add (DecayScale.Moderate.const s 1))
  have hu := (DecayScale.Moderate.const s 2).add ((DecayScale.Moderate.const s 4).mul h.reg)
  exact (hu.add (hd.mul hT)).add ((DecayScale.Moderate.const s (√(Fintype.card I))).mul
    (hu.add hT))

end Comparison
end StrongAdditivity
