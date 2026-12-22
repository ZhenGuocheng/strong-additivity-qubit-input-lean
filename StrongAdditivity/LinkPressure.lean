import StrongAdditivity.BandVariation
import StrongAdditivity.MeanCalculus
import StrongAdditivity.OptimalPhaseBound

/-! # A necessary two-sign inequality for a penalty at a maximum -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Kronecker
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {Y : I → CMatrix A} {i : I} {W : CMatrix A}
variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I}
    {c a b δ : ℝ}

def Pressure (u : Regulation I) (Y : I → CMatrix A) (b : ℝ) :=
  ∀ i W, Flat Y i W → ∀ t : ℝ,
    (penalty u (shiftOne Y i W t) (Ioc 0 1) +
      penalty u (shiftOne Y i W (-t)) (Ioc 0 1))/2 ≤
    penalty u Y (Ioc 0 1) + t^2*(b*hsSq W)

theorem pressure_of_max {f : (I → CMatrix A) → ℝ} {k : I → ℝ}
    (h : ∀ X, f X + u.ε * penalty u X (Ioc 0 1) - c * tupleMass X ≤
        f Y + u.ε * penalty u Y (Ioc 0 1) - c * tupleMass Y)
    (hf : ∀ i W, Flat Y i W → Mean Y i W f (k i))
    (hb : ∀ i, c - k i ≤ u.ε * b) : Pressure u Y b := by
  intro i W hw t
  have h₁ := h (shiftOne Y i W t)
  have h₂ := h (shiftOne Y i W (-t))
  rw [hw.mass] at h₁ h₂
  rw [neg_sq] at h₂
  apply le_of_mul_le_mul_left _ u.pos
  linarith only [h₁,h₂,hf i W hw t,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb i) (hsSq_nonneg W)) (sq_nonneg t)]

theorem Pressure.phase (h : Pressure u Y b) (hδ : 0 < δ) (hy : GramFloor δ Y) (i : I) :
    PhaseBound (colG Y i) (rightT u Y i) b := by
  intro P hp
  have hl := penalty_phase u hδ hy i hp
  let W := phaseDir (Y i) P
  have hh := hl.add (LowerCurve.quadratic 0 (-(b * hsSq W)))
  have he : (trPair (rightT u Y i)
        (P * colG Y i * P - phaseComm (colG Y i) P * (colG Y i)⁻¹ * phaseComm (colG Y i) P)) +
        -(b*hsSq W) ≤ 0 := by
    apply LowerCurve.nonpos (f := fun t : ℝ =>
      ((penalty u (vary Y i P t) (Ioc 0 1) + penalty u (vary Y i P (-t)) (Ioc 0 1))/2 +
        (0 + t^2 * -(b*hsSq W))))
    · apply hh.compare
      refine Eventually.of_forall fun t => ?_
      simp only [neg_neg,neg_zero,neg_sq]
      exact le_of_eq (by ring)
    refine Eventually.of_forall fun t => ?_
    have hu := h i W (flat_phase Y i hp) t
    change (penalty u (vary Y i P t) _ + penalty u (vary Y i P (-t)) _)/2 ≤
      penalty u Y _ + t^2*(b*hsSq W) at hu
    simp only [neg_zero,vary_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]
    linarith
  rw [trPair_sub,show hsSq W = (P * colG Y i * P).trace.re from (phaseMass_eq Y i hp).symm] at he
  linarith

theorem Flat.base_mean (h : Flat Y i W) (hk : RegularCoefficients K a) (ha : a ≤ 1)
    (hc : C.IsHermitian) :
    Mean Y i W (J₀ K C) (Real.log a - Fintype.card B - (C i i).re) := by
  have hg := h.gain (GainMap.full K hk.orthogonal) hk.pos ha (hk.left Y i)
  intro t
  have hu := hg t
  simp only [GainMap.value,blockGain,GainMap.full,one_mul] at hu
  have he (s : ℝ) : (blockCost C (shiftOne Y i W s)).re =
      (blockCost C Y).re + 2*s*costPair C Y (Pi.single i W) + s^2*((C i i).re*hsSq W) := by
    rw [shiftOne,blockCost_step hc,blockCost_single]
  simp only [J₀,he]
  linarith! only [hu]

end StrongAdditivity.IntegralProbe
