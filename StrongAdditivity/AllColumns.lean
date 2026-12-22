import StrongAdditivity.FaceEstimate

/-! # Two-row entropy compression for arbitrary finite families of rectangular blocks -/

noncomputable section
namespace StrongAdditivity.Columns
open Set Filter Topology

open Bloch Binary Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {A B J : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype J]

theorem defect_nonpos (Y : J → Block A B) (w : J → ℝ) (hw : 0 ≤ w) :
    defect Y w ≤ 0 := by
  classical
  induction hn : Fintype.card J using Nat.strong_induction_on generalizing J with
  | h n ih =>
    refine simplex_bound (continuous_defect Y) (defect_zero Y)
      (fun v _ _ hr => defect_scale Y v hr.le)
      (qubit_cone Y) (defect_empty Y) (defect_midpoint Y) ?_
      (face_initial Y) (face_remove Y) w hw
    intro u hu h
    obtain ⟨j,hj⟩ := h
    have hs : Fintype.card {i : J // i ≠ j} < n := by
      rw [← hn]
      exact Fintype.card_subtype_lt (x := j) (not_not.mpr rfl)
    rw [← omit_zero Y hu hj]
    exact ih _ hs _ _ (fun i => hu i) rfl

theorem all_columns (Y : J → Block A B) :
    G (array Y) + ∑ j, offset (Y j) ≤ entropySum (∑ j, vector (Y j)) := by
  have he := defect_nonpos Y (fun _ => 1) (fun _ => zero_le_one)
  simp only [defect,matrixStat,cellStat,qubitStat,weighted,LinearMap.coe_mk,
    AddHom.coe_mk,one_smul] at he
  rw [G,array_prod]
  linarith only [he]

end StrongAdditivity.Columns
