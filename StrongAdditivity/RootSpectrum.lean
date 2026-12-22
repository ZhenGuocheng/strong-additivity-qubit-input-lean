import StrongAdditivity.QubitSpectrum
import StrongAdditivity.ColumnStats
import StrongAdditivity.Phases

/-! # The entropy of the scalar square-root table -/

noncomputable section
namespace StrongAdditivity.Columns
open Set Filter Topology

open Bloch Binary Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {J : Type} [Fintype J] [DecidableEq J]

def scalarGram (p : Law (Bit × J)) := coeff (rootKet p).amp * (coeff (rootKet p).amp)ᴴ

theorem scalar_entry (p : Law (Bit × J)) (i k : Bit) :
    scalarGram p i k = ((∑ j, √(p (i,j)) * √(p (k,j)) : ℝ) : ℂ) := by
  simp [scalarGram,coeff,rootKet,Matrix.mul_apply,Matrix.conjTranspose_apply]

theorem scalar_diag (p : Law (Bit × J)) (i : Bit) :
    (scalarGram p i i).re = ∑ j, p (i,j) := by
  rw [scalar_entry,Complex.ofReal_re]
  exact Finset.sum_congr rfl fun j _ => Real.mul_self_sqrt (p.nonneg _)

theorem scalar_picture (p : Law (Bit × J)) :
    picture (scalarGram p) = ∑ j, column (p (0,j)) (p (1,j)) := by
  have hn : 0 ≤ ∑ j, √(p (0,j)) * √(p (1,j)) :=
    Finset.sum_nonneg fun _ _ => by positivity
  unfold picture
  rw [scalar_diag,scalar_diag,scalar_entry,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
  apply Prod.ext
  · simp only [Prod.fst_sum,column,Finset.sum_add_distrib]
  · rw [Prod.snd_sum]
    apply Prod.ext
    · simp only [Prod.fst_sum,column,Finset.mul_sum,mul_assoc]
    · simp only [Prod.snd_sum,column,Finset.sum_sub_distrib]

theorem root_entropy (p : Law (Bit × J)) :
    entropySum (∑ j, column (p (0,j)) (p (1,j))) = -ent (rootKet p) := by
  rw [← scalar_picture,← G_unit]
  exact (g_picture (posSemidef_self_mul_conjTranspose (coeff (rootKet p).amp)).isHermitian).symm

end StrongAdditivity.Columns
