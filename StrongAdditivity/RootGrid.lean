import StrongAdditivity.GridCut

/-! # The lower endpoint weight and both operator comparisons on logarithmic intervals -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Frequency MeasureTheory Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A] {X Y : CMatrix A} {U : BasisU A}
    {d : A → ℝ} {t b : ℝ}
variable {δ x y : ℝ} {r : A → ℝ} {H : CMatrix A}

def rootValue (δ t : ℝ) (k : ℤ) := Real.exp (gridEdge δ t k / 2)

theorem rootValue_bounds (hδ : 0 < δ) (hx : 0 < x) (t : ℝ) :
    let v := rootValue δ t (gridLabel δ t (Real.log x))
    v ≤ √x ∧ √x ≤ Real.exp (δ/2) * v := by
  have hr := grid_range hδ t (Real.log x)
  have he : √x = Real.exp (Real.log x / 2) := by rw [← Real.log_sqrt hx.le,Real.exp_log
    (Real.sqrt_pos.mpr hx)]
  dsimp only [rootValue]
  rw [he,← Real.exp_add]
  exact ⟨Real.exp_le_exp.mpr (by linarith only [hr.1]),
    Real.exp_le_exp.mpr (by linarith only [hr.2])⟩

def rootGrid (U : BasisU A) (r : A → ℝ) (δ t : ℝ) :=
  grid U (fun i => Real.log (r i)) δ (rootValue δ) t

theorem rootGrid_frame (U : BasisU A) (r : A → ℝ) (δ t : ℝ) :
    inFrame U (rootGrid U r δ t).round =
      realDiag (fun i => rootValue δ t (gridLabel δ t (Real.log (r i)))) :=
  in_out_frame U _

theorem rootGrid_order (hr : ∀ i, 0 < r i) (hδ : 0 < δ)
    (he : inFrame U H = realDiag (fun i => √(r i))) (t : ℝ) :
    let D := (rootGrid U r δ t).round
    D ≤ H ∧ H ≤ Real.exp (δ/2) • D := by
  dsimp only
  constructor
  · apply (inFrame_mono_iff U).mp
    rw [he,rootGrid_frame]
    exact realDiag_mono fun i => (rootValue_bounds hδ (hr i) t).1
  · apply (inFrame_mono_iff U).mp
    rw [he,inFrame_smul,rootGrid_frame,realDiag_smul]
    exact realDiag_mono fun i => (rootValue_bounds hδ (hr i) t).2

theorem rootGrid_square (hr : ∀ i, 0 < r i) (hδ : 0 < δ)
    (he : inFrame U H = realDiag (fun i => √(r i))) (t : ℝ) :
    let D := (rootGrid U r δ t).round
    D*D ≤ H*H ∧ H*H ≤ Real.exp δ • (D*D) := by
  constructor
  · apply (inFrame_mono_iff U).mp
    rw [inFrame_mul,inFrame_mul,he,rootGrid_frame,realDiag_mul,realDiag_mul]
    exact realDiag_mono fun i => mul_self_le_mul_self (Real.exp_pos _).le
      (rootValue_bounds hδ (hr i) t).1
  · apply (inFrame_mono_iff U).mp
    rw [inFrame_mul,inFrame_smul,inFrame_mul,he,rootGrid_frame,realDiag_mul,realDiag_mul,
      realDiag_smul]
    apply realDiag_mono
    intro i
    have hh := mul_self_le_mul_self (Real.sqrt_nonneg _) (rootValue_bounds hδ (hr i) t).2
    rwa [mul_mul_mul_comm (Real.exp _) _ (Real.exp _),← Real.exp_add,add_halves] at hh

end StrongAdditivity
