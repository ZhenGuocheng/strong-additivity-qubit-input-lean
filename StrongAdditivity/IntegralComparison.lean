import StrongAdditivity.AdmissibleProbe
import StrongAdditivity.ComparisonFormula
import StrongAdditivity.Probe

/-! # Uniform two-copy comparison over all allowed probe parameters -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    (v : w.Probe) (d : w.Cut)

structure Component (u : Regulation I) (B E : Type) [Fintype B] [Fintype E] (a : ℝ) where
  map : GainMap I
  left : Bool
  ok : Admissible u B E a map left

variable {a : ℝ}

def selected (j : ℕ) (P : Component u B E a) :=
  if P.left then v.D j else v.T j

def Close : Prop := ∀ᶠ j in atTop, √(tupleMass (v.D j - v.T j)) ≤ d.rate j ^ 128

theorem comparison [Nonempty I] (ha : 0 < a) (ha' : a ≤ 1) (he : Close v d)
    (P : ℕ → Component u B E a) :
    Comparison (A := fun j => (w j).A) w.scale d.rate
      (fun j => gramFactor I a (v.b j ^ 2)) (fun j => (P j).map)
      (fun j => (w j).Y) v.D v.T (fun j => selected v j (P j)) := by
  have hf : w.scale.Moderate (fun j => (P j).map.factor) := by
    apply (DecayScale.Moderate.const w.scale (variationFactor I B)).of_bound
    exact Eventually.of_forall fun j => (abs_of_nonneg (P j).map.factor_nonneg).trans_le
      (P j).ok.factor
  refine ⟨d.pos,d.small,d.fast_rate,d.moderate_window,?_,?_,
    fun j => (P j).ok.fit ha ha' (v.actions j),fun j => (w j).upper,?_,?_,hf,?_,he⟩
  · simp only [gramFactor,div_eq_mul_inv]
    exact (DecayScale.Moderate.const w.scale ((Fintype.card I : ℝ)^2)).mul
      ((v.bound.pow 2).mul (DecayScale.Moderate.const w.scale a⁻¹))
  · intro j
    exact (pow_pos (v.actions j).pos 2).trans_le
      (gramFactor_ge I ha ha' (sq_nonneg _))
  · apply (DecayScale.Moderate.const w.scale ((Fintype.card B : ℝ) + 2)).of_bound
    refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (P j).ok.dimB
  · apply (DecayScale.Moderate.const w.scale ((Fintype.card E : ℝ) + 2)).of_bound
    refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (P j).ok.dimE
  · apply (v.bound.mul (hf.mul (w.moderate_mass.add
      (DecayScale.Moderate.const w.scale 1)).sqrt)).of_bound
    refine Eventually.of_forall fun j => ?_
    let _ : Nonempty (w j).A := nonempty_of_mass
      (by linarith [(w j).lower] : 0 < tupleMass (w j).Y)
    rw [abs_of_nonneg (HS_nonneg _)]
    exact (v.actions j).right_bound (S := (P j).map) (P j).ok.row

end StrongAdditivity.IntegralProbe
