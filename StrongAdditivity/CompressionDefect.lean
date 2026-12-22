import StrongAdditivity.ColumnStats
import StrongAdditivity.PeakIndependence

/-! # The homogeneous defect of the two-row entropy inequality -/

noncomputable section
namespace StrongAdditivity.Columns
open Set Filter Topology

open Bloch Binary Matrix QIT
open scoped MatrixOrder ComplexOrder
open scoped Matrix.Norms.L2Operator

variable {A B J : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype J]

def defect (Y : J → Block A B) (w : J → ℝ) :=
  g (matrixStat Y w) - entropySum (qubitStat Y w) + cellStat Y w

theorem continuous_defect (Y : J → Block A B) : Continuous (defect Y) := by
  have hm : Continuous (matrixStat Y) := (matrixStat Y).continuous_of_finiteDimensional
  have hq : Continuous (qubitStat Y) := (qubitStat Y).continuous_of_finiteDimensional
  have hc : Continuous (cellStat Y) := (cellStat Y).continuous_of_finiteDimensional
  exact ((continuous_g_hermitian hm (matrixStat_herm Y)).sub
    (continuous_entropySum.comp hq)).add hc

theorem defect_scale (Y : J → Block A B) (w : J → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    defect Y (r • w) = r * defect Y w := by
  rw [defect,defect,map_smul,map_smul,map_smul,smul_eq_mul,g_scale (matrixStat_herm Y w),
    entropy_scale hr,qubit_mass]
  ring

theorem defect_zero (Y : J → Block A B) : defect Y 0 = 0 := by
  simpa only [zero_smul,zero_mul] using defect_scale Y 0 (r := 0) le_rfl

theorem defect_midpoint (Y : J → Block A B) : Midpoint (defect Y) (qubitStat Y) := by
  intro w v ha hb he
  have hm : matrixStat Y w = (1/2 : ℝ) • matrixStat Y (w-v) + (1/2 : ℝ) • matrixStat Y (w+v) := by
    rw [← smul_add,← map_add,show w-v+(w+v) = w+w by abel,map_add,smul_add,
      ← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  have h := g_convex (matrixStat_psd Y ha).nonneg (matrixStat_psd Y hb).nonneg
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hm
  have h1 : qubitStat Y (w-v) = qubitStat Y w := by rw [map_sub,he,sub_zero]
  have h2 : qubitStat Y (w+v) = qubitStat Y w := by rw [map_add,he,add_zero]
  simp only [defect,h1,h2,map_add (cellStat Y),map_sub (cellStat Y)]
  linarith only [h]

theorem offset_zero : offset (0 : Block A B) = 0 := by
  have h (i : Bit) : strip (0 : Block A B) i = 0 := rfl
  simp [offset,blockMass,h,hsSq,G_zero]

theorem defect_empty (Y : J → Block A B) (w : J → ℝ) (hw : 0 ≤ w)
    (hq : qubitStat Y w = 0) : defect Y w ≤ 0 := by
  have hs : (∑ j, w j * hsSq (Y j)) = 0 := by
    have he : massQ (∑ j, w j • vector (Y j)) = 0 := congrArg massQ hq
    rw [mass_sum] at he
    have hx (j : J) : massQ (w j • vector (Y j)) = w j * hsSq (Y j) := by
      rw [← vector_mass]; rfl
    simpa only [hx] using he
  have hy (j : J) : w j = 0 ∨ Y j = 0 := by
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hw i) (hsSq_nonneg (Y i)))).mp hs j (Finset.mem_univ j)
    rw [← HS_sq,mul_eq_zero,sq_eq_zero_iff,HS_zero_iff] at he
    exact he
  have hm : matrixStat Y w = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rcases hy j with e|e <;> simp [e]
  have hc : cellStat Y w = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rcases hy j with e|e <;> simp [e,offset_zero]
  simp [defect,hq,hm,hc,g_zero,entropySum,hi,lo,rad,massQ,off,diff]

end StrongAdditivity.Columns
