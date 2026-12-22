import StrongAdditivity.BinaryBound
import StrongAdditivity.QubitPhases

/-! # The six coefficients of a supporting linear functional -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

open Binary Matrix QIT
open scoped ComplexOrder MatrixOrder

def price (l : Data →ₗ[ℝ] ℝ) : Price :=
  ⟨fun p => l (Pi.single p 1,0),fun i => l (0,Pi.single i 1)⟩

theorem as_charge (l : Data →ₗ[ℝ] ℝ) (p : Tab) (d : Rows) :
    (price l).charge p d = l (p,d) := by
  let f := l.comp (LinearMap.inl ℝ Tab Rows)
  let g := l.comp (LinearMap.inr ℝ Tab Rows)
  have h : l (p,d) = f p + g d := by
    change l (p,d) = l (p,0) + l (0,d)
    rw [← map_add]
    simp
  rw [h]
  conv_rhs => rw [pi_eq_sum_univ' p,pi_eq_sum_univ' d,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul,Price.charge,price]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem priced {l : Data →ₗ[ℝ] ℝ} (hl : ∀ X : Data, 0 ≤ X → envelope 0 X ≤ l X) :
    ScalarBound (price l) := by
  intro L B
  rw [as_charge]
  exact (scalar_envelope L B).trans (hl _ ⟨weights_nn L,rows_nn B⟩)

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [DecidableEq A] [DecidableEq B] in
theorem cellMass_nn (X : Matrix (Bit × A) (Bit × B) ℂ) : 0 ≤ cellMass X :=
  fun _ => hsSq_nonneg _

omit [DecidableEq A] in
theorem diagMass_nn {V : Side A} (hv : V.PosSemidef) : 0 ≤ diagMass V :=
  fun i => Finset.sum_nonneg fun a _ => (hv.diag_nonneg (i := (i,a))).1

end StrongAdditivity.Bloch
