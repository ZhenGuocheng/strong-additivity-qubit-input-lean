import StrongAdditivity.FrameRecovery
import StrongAdditivity.FrameSizes

/-! # The compact flagged map, its two ranges and the inverse on those ranges -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace CoefficientFrame
open scoped Kronecker MatrixOrder ComplexOrder

variable {I B E F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {K : I → Matrix B E ℂ} {a : ℝ} (s : ∀ i, SVDBasis (K i))

def leftFrame (a : ℝ) := frame a fun i => (s i).L.matrix
def rightFrame (a : ℝ) := frame a fun i => (s i).R.matrix
def values (i : I) := realDiag (s i).d
def reciprocals (i : I) := realDiag fun j => ((s i).d j)⁻¹

theorem both_frames (ha : 0 ≤ a) (ha' : a ≤ 1) :
    a • (1:CMatrix (Σ i, (s i).A)) ≤ (leftFrame s a)ᴴ * leftFrame s a ∧
    a • (1:CMatrix (Σ i, (s i).A)) ≤ (rightFrame s a)ᴴ * rightFrame s a :=
  ⟨lower _ (fun i => (s i).L.isometry) ha ha',lower _ (fun i => (s i).R.isometry) ha ha'⟩

theorem inverse_bounds (ha : 0 < a) (ha' : a ≤ 1) :
    decoder (leftFrame s a) * (decoder (leftFrame s a))ᴴ ≤
        a⁻¹ • (1:CMatrix (Σ i, (s i).A)) ∧
    decoder (rightFrame s a) * (decoder (rightFrame s a))ᴴ ≤
        a⁻¹ • (1:CMatrix (Σ i, (s i).A)) := by
  obtain ⟨hl,hr⟩ := both_frames s ha.le ha'
  exact ⟨decoder_bound ha hl,decoder_bound ha hr⟩

theorem flagged_factorization (a : ℝ) (Y : I → CMatrix F) :
    combine (flagged a K) Y =
      assemble (leftFrame s a) (rightFrame s a) (middle (values s) Y) := by
  exact factor (fun i => (s i).L.matrix) (fun i => (s i).R.matrix) (values s)
    K (fun i => (s i).eqn) a Y

theorem invertible_on_ranges (ha : 0 < a) (ha' : a ≤ 1) (Y : I → CMatrix F)
    (hy : ∀ i, IsUnit (Y i)) :
    IsUnit (compress (leftFrame s a) (rightFrame s a) (combine (flagged a K) Y)) := by
  obtain ⟨hl,hr⟩ := both_frames s ha.le ha'
  have hx : ∀ i, (Y i)⁻¹ * Y i = 1 := fun i =>
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hy i))
  have hc : ∀ i, reciprocals s i * values s i = 1 := fun i => realDiag_inv _ (s i).pos
  rw [flagged_factorization s]
  have hh := inverse_compressed ha hl hr hc hx
  exact ⟨⟨_,_,mul_eq_one_comm.mp hh,hh⟩,rfl⟩

theorem flagged_cancellation (ha : 0 < a) (ha' : a ≤ 1)
    (Y W : I → CMatrix F) (hy : ∀ i, IsUnit (Y i)) :
    inverseOnRanges (leftFrame s a) (rightFrame s a)
      (middle (reciprocals s) (fun i => (Y i)⁻¹)) *
        combine (flagged a K) (fun i => Y i * W i) =
      (decoder (rightFrame s a) ⊗ₖ (1:CMatrix F))ᴴ *
        middle (A := fun i => (s i).A) (fun _ => 1) W *
          (rightFrame s a ⊗ₖ (1:CMatrix F))ᴴ := by
  have hx : ∀ i, (Y i)⁻¹ * Y i = 1 := fun i =>
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hy i))
  have hc : ∀ i, reciprocals s i * values s i = 1 := fun i => realDiag_inv _ (s i).pos
  rw [flagged_factorization s]
  exact cancellation ha (both_frames s ha.le ha').1 _ hc hx W

end CoefficientFrame

end StrongAdditivity
