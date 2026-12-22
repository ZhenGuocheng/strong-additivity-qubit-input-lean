import StrongAdditivity.CompressionDefect

/-! # Scaling each column by the square root of its weight -/

noncomputable section
namespace StrongAdditivity.Columns
open Set Filter Topology

open Bloch Binary Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {A B J : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype J]

def entry (Y : Block A B) : Side A × Q × ℝ :=
  (Y * Yᴴ,vector Y,offset Y)

omit [Fintype A] [DecidableEq A] in
theorem gram_sqrt (Y : Block A B) {r : ℝ} (hr : 0 ≤ r) :
    (√r • Y) * (√r • Y)ᴴ = r • (Y * Yᴴ) := by
  rw [Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← sq,Real.sq_sqrt hr]

omit [DecidableEq A] in
theorem block_sqrt (Y : Block A B) {r : ℝ} (hr : 0 ≤ r) (i : Bit) :
    blockMass (√r • Y) i = r * blockMass Y i := by
  change hsSq (√r • strip Y i) = _
  rw [scale_sq,Real.sq_sqrt hr]
  rfl

theorem offset_sqrt (Y : Block A B) {r : ℝ} (hr : 0 ≤ r) :
    offset (√r • Y) = r * offset Y := by
  rw [offset,offset,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [block_sqrt Y hr,phi_mul,show strip (√r • Y) i = √r • strip Y i from rfl,
    G_real_scale,Real.sq_sqrt hr,blockMass]
  ring

theorem entry_zero : entry (0 : Block A B) = 0 := by
  rw [entry,offset_zero,Matrix.zero_mul]
  have hz (i : Bit) : blockMass (0 : Block A B) i = 0 := by
    change hsSq (0 : Matrix A B ℂ) = 0
    simp [hsSq]
  simp only [vector,hz,column,Real.sqrt_zero,mul_zero,add_zero,sub_zero]
  rfl

theorem entry_sqrt (Y : Block A B) {r : ℝ} (hr : 0 ≤ r) :
    entry (√r • Y) = r • entry Y := by
  have he : vector (√r • Y) = r • vector Y := by
    rw [vector,block_sqrt Y hr,block_sqrt Y hr,column_scale hr]
    rfl
  rw [entry,gram_sqrt Y hr,he,offset_sqrt Y hr]
  rfl

theorem sum_entries (Y : J → Block A B) {w : J → ℝ} (hw : 0 ≤ w) :
    (∑ j, entry (√(w j) • Y j)) = (matrixStat Y w,qubitStat Y w,cellStat Y w) := by
  have he (j : J) := entry_sqrt (Y j) (hw j)
  simp only [he]
  apply Prod.ext
  · rw [Prod.fst_sum]
    rfl
  · rw [Prod.snd_sum]
    apply Prod.ext
    · rw [Prod.fst_sum]
      rfl
    · rw [Prod.snd_sum]
      rfl

end StrongAdditivity.Columns
