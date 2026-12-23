import StrongAdditivity.TestBudget

/-! # Uniformity over the Hilbert–Schmidt unit ball -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I : Type} [Fintype I] {A : ℕ → Type} [∀ j, Fintype (A j)] {s : DecayScale}

/-- Rapid decay in the dual of the Hilbert--Schmidt tuple norm. -/
def DualSmall (s : DecayScale) (f : (j : ℕ) → (I → CMatrix (A j)) → ℝ) :=
  ∃ z : ℕ → ℝ, s.Fast z ∧ (∀ j, 0 ≤ z j) ∧
    ∀ᶠ j in atTop, ∀ Z, tupleMass Z ≤ 1 → |f j Z| ≤ z j

namespace DualSmall
variable {f : (j : ℕ) → (I → CMatrix (A j)) → ℝ}

theorem of_sequences
    (h : ∀ Z : (j : ℕ) → I → CMatrix (A j), s.Moderate (fun j => tupleMass (Z j)) →
      s.Fast fun j => f j (Z j)) : DualSmall s f := by
  let X := fun j => {Z : I → CMatrix (A j) // tupleMass Z ≤ 1}
  let _ : ∀ j, Nonempty (X j) := fun _ => ⟨⟨0,by simp⟩⟩
  have ah (Z : (j : ℕ) → X j) : s.Fast (fun j => f j (Z j).val) := by
    apply h
    apply (DecayScale.Moderate.const s 1).of_bound
    exact Eventually.of_forall fun j => (abs_of_nonneg (tupleMass_nonneg _)).trans_le (Z j).property
  obtain ⟨z,hz,hp,he⟩ := uniform_majorant (fun j (Z : X j) => f j Z.val) ah
  exact ⟨z,hz,hp,he.mono fun _ hj Z hZ => hj ⟨Z,hZ⟩⟩

theorem apply (h : DualSmall s f)
    (hh : ∀ᶠ j in atTop, ∀ (r : ℝ) Z, f j (r • Z) = r * f j Z)
    {Z : (j : ℕ) → I → CMatrix (A j)} (hz : s.Moderate fun j => tupleMass (Z j)) :
    s.Fast fun j => f j (Z j) := by
  obtain ⟨g,hg,_,he⟩ := h
  apply (((DecayScale.Moderate.const s 1).add hz.sqrt).mul_fast hg).of_bound
  filter_upwards [hh,he] with j hj h'j
  let b := 1 + √(tupleMass (Z j))
  have hb : 0 < b := by unfold b; positivity
  have ht : tupleMass (b⁻¹ • Z j) ≤ 1 := by
    rw [tupleMass_scale,inv_pow,← div_eq_inv_mul,div_le_one (pow_pos hb 2)]
    unfold b
    nlinarith [Real.sqrt_nonneg (tupleMass (Z j)),Real.sq_sqrt (tupleMass_nonneg (Z j))]
  have hu := h'j _ ht
  rw [hj,abs_mul,abs_of_pos (inv_pos.mpr hb),← div_eq_inv_mul,div_le_iff₀ hb,mul_comm (g j)] at hu
  exact hu
end DualSmall

end StrongAdditivity.IntegralProbe
