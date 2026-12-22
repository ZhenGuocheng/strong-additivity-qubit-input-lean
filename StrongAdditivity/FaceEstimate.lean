import StrongAdditivity.TwoSlots
import StrongAdditivity.TwoEntries
import StrongAdditivity.ThreeReduction

/-! # The two face estimates for the weighted defect -/

noncomputable section
namespace StrongAdditivity.Columns
open Set Filter Topology

open Bloch Binary Matrix QIT
open scoped MatrixOrder ComplexOrder

theorem positive_mass {A : Q} (h : cone A) (hn : A ≠ 0) : 0 < massQ A := by
  by_contra! hz
  have hr := rad_nn A
  have hm := h.trans hz
  have he := le_antisymm hm hr
  have hs := rad_sq A
  rw [he] at hs
  apply hn
  refine Prod.ext (show massQ A = 0 from le_antisymm hz (hr.trans h)) (Prod.ext ?_ ?_)
  · change off A = 0
    nlinarith [sq_nonneg (diff A)]
  · change diff A = 0
    nlinarith [sq_nonneg (off A)]

variable {A B J : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype J]

omit [DecidableEq B] in
theorem realize (Y : J → Block A B) {w : J → ℝ} (hw : 0 ≤ w)
    (s : Finset J) (hs : s.card ≤ 2) (hz : ∀ j, j ∉ s → w j = 0) :
    ∃ X : Matrix (Bit × A) (Bit × B) ℂ, X * Xᴴ = matrixStat Y w ∧
      gram (cellMass X) = qubitStat Y w ∧ cells (cellMass X) - localSum X = cellStat Y w := by
  obtain ⟨P,hP⟩ := two_entries Y hw s hs hz
  refine ⟨array P,?_,?_,?_⟩
  · rw [array_gram]
    exact congrArg Prod.fst hP
  · rw [array_qubit]
    exact congrArg (fun x => x.2.1) hP
  · rw [array_cells]
    exact congrArg (fun x => x.2.2) hP

theorem face_initial (Y : J → Block A B) (hc : Fintype.card J ≤ 2)
    (w : J → ℝ) (hw : 0 ≤ w) : defect Y w ≤ 0 := by
  obtain ⟨X,h1,h2,h3⟩ := realize Y hw Finset.univ hc (by simp)
  have h := binary_initial X
  rw [h1,h2,h3] at h
  rw [defect]
  linarith

theorem face_remove (Y : J → Block A B) : Removal (defect Y) (qubitStat Y) := by
  classical
  intro hc hi u v hu hv hv' hz hr hk
  obtain ⟨j,hj⟩ := hz
  let s := Finset.univ.erase j
  have hs : s.card ≤ 2 := by simp [s,Finset.card_erase_of_mem,hc]
  have he (i : J) (h : i ∉ s) : v i = 0 := by
    have e : i = j := by simpa [s] using h
    rwa [e]
  obtain ⟨X,h1,h2,h3⟩ := realize Y hv s hs he
  have hm : 0 < massQ (gram (cellMass X)) := by
    rw [h2]
    exact positive_mass (qubit_cone Y v hv).1 (fun e => hv' (hi (e.trans (map_zero _).symm)))
  obtain ⟨ha,ht⟩ := point_of_reg hr
  rw [qubit_diag] at ha ht
  have h0 : aux (diagMass (matrixStat Y u)) (off (qubitStat Y u)) = qubitStat Y u := by
    rw [← qubit_diag,read_diagonal]
  have hg : gap (gram (cellMass X)) (diagMass (matrixStat Y u)) (off (qubitStat Y u)) = 0 := by
    rw [gap,h0,h2,← map_add,hk,sub_self]
  have h := binary_stationary X (matrixStat_psd Y hu) hm ha ht hg
  rw [h1,h2,h3,h0,add_comm (matrixStat Y v)] at h
  rw [defect,defect,map_add,map_add,map_add]
  linarith only [h]

end StrongAdditivity.Columns
