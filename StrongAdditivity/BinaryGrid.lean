import StrongAdditivity.ScoreContinuous
import StrongAdditivity.ScoreScale
import StrongAdditivity.BlockAdjoint
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Four visible blocks and an auxiliary positive contribution -/

noncomputable section
namespace StrongAdditivity.Binary
open QIT Matrix
open scoped MatrixOrder ComplexOrder

abbrev Bit := Fin 2
abbrev Cell := Bit × Bit
abbrev Side (A : Type) := Matrix (Bit × A) (Bit × A) ℂ
abbrev Grid (A : Type) := Side A × Side A

structure Price where
  visible : Cell → ℝ
  extra : Bit → ℝ

variable {A B : Type}

def cell (X : Matrix (Bit × A) (Bit × B) ℂ) (p : Cell) : Matrix A B ℂ :=
  Matrix.of fun i j => X (p.1,i) (p.2,j)

def strip (X : Matrix (Bit × A) B ℂ) (i : Bit) : Matrix A B ℂ :=
  Matrix.of fun a j => X (i,a) j

def wide (T : Grid A) := fromCols T.1 T.2

theorem cell_line (X Y : Matrix (Bit × A) (Bit × B) ℂ) (p : Cell) (t : ℝ) :
    cell (X + t • Y) p = cell X p + t • cell Y p := rfl

theorem strip_line (X Y : Matrix (Bit × A) B ℂ) (i : Bit) (t : ℝ) :
    strip (X + t • Y) i = strip X i + t • strip Y i := rfl

theorem wide_line (T S : Grid A) (t : ℝ) : wide (T + t • S) = wide T + t • wide S := by
  ext i j
  cases j <;> rfl

theorem wide_scale (T : Grid A) (t : ℝ) : wide (t • T) = t • wide T := by
  ext i j
  cases j <;> rfl

variable [Fintype A] [Fintype B]

def size (T : Grid A) := hsSq T.1 + hsSq T.2
def Price.cost (u : Price) (T : Grid A) :=
  (∑ p, u.visible p * hsSq (cell T.1 p)) + ∑ i, u.extra i * hsSq (strip T.2 i)
def Price.quota (u : Price) (c : ℝ) (T : Grid A) := u.cost T + c * size T

theorem wide_gram (T : Grid A) :
    wide T * (wide T)ᴴ = T.1 * T.1ᴴ + T.2 * T.2ᴴ := by
  rw [wide,conjTranspose_fromCols_eq_fromRows_conjTranspose,fromCols_mul_fromRows]

theorem wide_sq (T : Grid A) : hsSq (wide T) = size T := by
  rw [hsSq,wide_gram,trace_add,Complex.add_re]
  rfl

theorem cells_sq (X : Matrix (Bit × A) (Bit × B) ℂ) :
    ∑ p, hsSq (cell X p) = hsSq X := by
  simp only [hsSq_sum,Fintype.sum_prod_type,cell,Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem strips_sq (X : Matrix (Bit × A) B ℂ) :
    ∑ i, hsSq (strip X i) = hsSq X := by
  simp only [hsSq_sum,Fintype.sum_prod_type,strip,Matrix.of_apply]

theorem scale_sq (X : Matrix A B ℂ) (r : ℝ) : hsSq (r • X) = r^2 * hsSq X := by
  rw [← HS_sq,HS_smul,mul_pow,sq_abs,HS_sq]

theorem scale_size (T : Grid A) (r : ℝ) : size (r • T) = r^2 * size T := by
  simp only [size,Prod.smul_fst,Prod.smul_snd,scale_sq,mul_add]

theorem size_nn (T : Grid A) : 0 ≤ size T :=
  add_nonneg (hsSq_nonneg _) (hsSq_nonneg _)

theorem eq_zero {T : Grid A} (h : size T = 0) : T = 0 := by
  rw [size,← HS_sq,← HS_sq] at h
  apply Prod.ext
  · exact (HS_zero_iff _).mp (by nlinarith [sq_nonneg (HS T.2)])
  · exact (HS_zero_iff _).mp (by nlinarith [sq_nonneg (HS T.1)])

theorem Price.scale_cost (u : Price) (T : Grid A) (r : ℝ) :
    u.cost (r • T) = r^2 * u.cost T := by
  unfold cost
  simp only [Prod.smul_fst,Prod.smul_snd,
    show ∀ p, cell (r • T.1) p = r • cell T.1 p from fun _ => rfl,
    show ∀ i, strip (r • T.2) i = r • strip T.2 i from fun _ => rfl,
    scale_sq,mul_add,Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [DecidableEq A]

def localG (T : Grid A) := (∑ p, G (cell T.1 p)) + G T.2
def gain (T : Grid A) := G (wide T) - localG T
def Price.score (u : Price) (T : Grid A) := gain T - u.cost T

theorem scale_local (T : Grid A) (r : ℝ) :
    localG (r • T) = phi (r^2) * size T + r^2 * localG T := by
  simp only [localG,Prod.smul_fst,Prod.smul_snd,
    show ∀ p, cell (r • T.1) p = r • cell T.1 p from fun _ => rfl,
    G_real_scale,Finset.sum_add_distrib,← Finset.mul_sum,cells_sq,size]
  ring

theorem Price.scale_score (u : Price) (T : Grid A) (r : ℝ) :
    u.score (r • T) = r^2 * u.score T := by
  rw [score,gain,wide_scale,G_real_scale,wide_sq,scale_local,scale_cost,score,gain]
  ring

end StrongAdditivity.Binary
