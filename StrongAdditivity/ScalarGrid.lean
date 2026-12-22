import StrongAdditivity.BinaryGrid
import StrongAdditivity.DirectSum

/-! # Splitting the binary functional into independent scalar contributions -/

noncomputable section
namespace StrongAdditivity.Binary
open QIT Matrix
open scoped MatrixOrder ComplexOrder


def weights (L : CMatrix Bit) (p : Cell) := Complex.normSq (L p.1 p.2)
def rows (B : CMatrix Bit) (i : Bit) := ((B * Bᴴ) i i).re

def Price.charge (u : Price) (p : Cell → ℝ) (d : Bit → ℝ) :=
  (∑ j, u.visible j * p j) + ∑ i, u.extra i * d i

def ScalarBound (u : Price) : Prop :=
  ∀ L B : CMatrix Bit, g (L * Lᴴ + B * Bᴴ) - ((∑ p, phi (weights L p)) + G B) ≤
    u.charge (weights L) (rows B)

variable {A : Type} [Fintype A] [DecidableEq A]

def assemble (L B : A → CMatrix Bit) : Grid A :=
  (Matrix.blockDiagonal L,Matrix.blockDiagonal B)

omit [Fintype A] in
theorem cell_assemble (L : A → CMatrix Bit) (p : Cell) :
    cell (Matrix.blockDiagonal L) p = diagonal fun a => L a p.1 p.2 := by
  ext i j
  simp [cell,Matrix.blockDiagonal_apply,Matrix.diagonal_apply]

theorem cell_weight (L : A → CMatrix Bit) (p : Cell) :
    hsSq (cell (Matrix.blockDiagonal L) p) = ∑ a, weights (L a) p := by
  rw [cell_assemble,hsSq_sum]
  simp [Matrix.diagonal_apply,weights,apply_ite Complex.normSq]

omit [DecidableEq A] in
theorem strip_diag {B : Type} [Fintype B] (X : Matrix (Bit × A) B ℂ) (i : Bit) :
    hsSq (strip X i) = ∑ a, ((X * Xᴴ) (i,a) (i,a)).re := by
  rw [hsSq,Matrix.trace,Complex.re_sum]
  rfl

theorem strip_weight (B : A → CMatrix Bit) (i : Bit) :
    hsSq (strip (Matrix.blockDiagonal B) i) = ∑ a, rows (B a) i := by
  rw [strip_diag,Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
  simp [rows]

theorem Price.assemble_cost (u : Price) (L B : A → CMatrix Bit) :
    u.cost (assemble L B) = ∑ a, u.charge (weights (L a)) (rows (B a)) := by
  simp only [cost,assemble,cell_weight,strip_weight,charge,Finset.mul_sum,Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm

theorem assemble_local (L B : A → CMatrix Bit) :
    localG (assemble L B) = ∑ a, ((∑ p, phi (weights (L a) p)) + G (B a)) := by
  simp only [localG,assemble,cell_assemble,G_diagonal,G_blockDiagonal,Finset.sum_add_distrib,weights]
  rw [Finset.sum_comm]

theorem assemble_wide (L B : A → CMatrix Bit) :
    G (wide (assemble L B)) = ∑ a, g (L a * (L a)ᴴ + B a * (B a)ᴴ) := by
  rw [G,wide_gram]
  simp only [assemble,Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul,
    ← Matrix.blockDiagonal_add]
  exact g_blockDiagonal _ fun a => ((posSemidef_self_mul_conjTranspose (L a)).add
    (posSemidef_self_mul_conjTranspose (B a))).isHermitian

theorem ScalarBound.assembled {u : Price} (h : ScalarBound u) (L B : A → CMatrix Bit) :
    u.score (assemble L B) ≤ 0 := by
  rw [Price.score,gain,assemble_wide,assemble_local,Price.assemble_cost,sub_nonpos,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun a _ => h (L a) (B a)

end StrongAdditivity.Binary
