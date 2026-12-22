import StrongAdditivity.ScalarDominates
import StrongAdditivity.AuxiliaryInterval
import StrongAdditivity.EntropyOrder

/-! # The three linear statistics of a weighted block array -/

noncomputable section
namespace StrongAdditivity.Columns
open Set Filter Topology

open Bloch Binary Matrix QIT
open scoped MatrixOrder ComplexOrder

abbrev Block (A B : Type) := Matrix (Bit × A) B ℂ

def weighted {J E : Type} [Fintype J] [AddCommMonoid E] [Module ℝ E] (f : J → E) :
    (J → ℝ) →ₗ[ℝ] E where
  toFun w := ∑ i, w i • f i
  map_add' w v := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a w := by simp only [Pi.smul_apply,smul_eq_mul,Finset.smul_sum,mul_smul,
    RingHom.id_apply]

variable {A B J : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype J]

def blockMass (Y : Block A B) (i : Bit) := hsSq (strip Y i)
def vector (Y : Block A B) := column (blockMass Y 0) (blockMass Y 1)
def offset (Y : Block A B) := ∑ i, (phi (blockMass Y i) - G (strip Y i))

def matrixStat (Y : J → Block A B) := weighted (fun j => Y j * (Y j)ᴴ)
def qubitStat (Y : J → Block A B) := weighted (fun j => vector (Y j))
def cellStat (Y : J → Block A B) := weighted (fun j => offset (Y j))

def diagonalQ (A : Q) : Rows := ![(massQ A + diff A)/2,(massQ A - diff A)/2]

theorem read_diagonal (A : Q) : aux (diagonalQ A) (off A) = A := by
  apply Prod.ext
  · change (massQ A + diff A)/2 + (massQ A - diff A)/2 = massQ A
    ring
  · apply Prod.ext
    · rfl
    · change (massQ A + diff A)/2 - (massQ A - diff A)/2 = diff A
      ring

omit [DecidableEq A] [DecidableEq B] in
theorem blockMass_nn (Y : Block A B) (i : Bit) : 0 ≤ blockMass Y i := hsSq_nonneg _

omit [DecidableEq A] [DecidableEq B] in
theorem vector_mass (Y : Block A B) : massQ (vector Y) = hsSq Y := by
  have he := strips_sq Y
  rw [Fin.sum_univ_two] at he
  exact he

omit [DecidableEq A] [DecidableEq B] in
theorem vector_diag (Y : Block A B) : diagonalQ (vector Y) = diagMass (Y * Yᴴ) := by
  funext i
  rw [diagMass_gram]
  change diagonalQ (vector Y) i = blockMass Y i
  fin_cases i <;> simp [diagonalQ,vector,column,massQ,diff]

omit [DecidableEq B] in
theorem matrixStat_psd (Y : J → Block A B) {w : J → ℝ} (h : 0 ≤ w) :
    (matrixStat Y w).PosSemidef := by
  apply nonneg_iff_posSemidef.mp
  exact Finset.sum_nonneg fun i _ => smul_nonneg (h i)
    (posSemidef_self_mul_conjTranspose (Y i)).nonneg

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem matrixStat_herm (Y : J → Block A B) (w : J → ℝ) :
    (matrixStat Y w).IsHermitian := by
  change (∑ i, w i • (Y i * (Y i)ᴴ)).IsHermitian
  rw [IsHermitian,conjTranspose_sum]
  simp only [conjTranspose_smul,star_trivial,conjTranspose_mul,conjTranspose_conjTranspose]

end StrongAdditivity.Columns
