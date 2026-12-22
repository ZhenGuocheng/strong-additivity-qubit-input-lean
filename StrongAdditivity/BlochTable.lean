import StrongAdditivity.ColumnSquares

/-! # Real data of the two visible columns -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

abbrev Tab := Fin 2 × Fin 2 → ℝ
abbrev Rows := Fin 2 → ℝ
abbrev Data := Tab × Rows

def pos (p : Tab) := ∀ i, 0 < p i
def col (p : Tab) (j : Fin 2) := column (p (0,j)) (p (1,j))
def gram (p : Tab) := col p 0 + col p 1
def bias (d : ℝ) : Q := (2*d,0,0)
def visible (p : Tab) (d : ℝ) := gram p + bias d
def vel (p v : Tab) (j : Fin 2) := changeCol (p (0,j)) (p (1,j)) (v (0,j)) (v (1,j))
def velocity (p v : Tab) := vel p v 0 + vel p v 1
def cost (p v : Tab) (j : Fin 2) := loss (p (0,j)) (p (1,j)) (v (0,j)) (v (1,j))
def penalty (p v : Tab) := cost p v 0 + cost p v 1
def fisher (p v : Tab) := ∑ i, (v i)^2 / p i

variable {p : Tab} {d k : ℝ}

theorem pos.nn (hp : pos p) : 0 ≤ p := fun i => (hp i).le

theorem bias_rad (d : ℝ) : rad (bias d) = 0 := by simp [rad,bias,off,diff]

theorem gram_cone (hp : 0 ≤ p) : cone (gram p) :=
  (column_cone (hp (0,0)) (hp (1,0))).add (column_cone (hp (0,1)) (hp (1,1)))

theorem gram_off (p : Tab) : 0 ≤ off (gram p) :=
  add_nonneg (column_nn (p (0,0)) (p (1,0))) (column_nn (p (0,1)) (p (1,1)))

theorem pos.gram (hp : pos p) : 0 < off (Bloch.gram p) :=
  add_pos (column_pos (hp (0,0)) (hp (1,0))) (column_pos (hp (0,1)) (hp (1,1)))

theorem visible_reg (hp : pos p) (hd : 0 < d) : Reg (visible p d) := by
  constructor
  · exact add_pos_of_pos_of_nonneg hp.gram (le_refl 0)
  · apply lt_of_le_of_lt (rad_triangle _ _)
    rw [bias_rad]
    exact add_lt_add_of_le_of_lt (gram_cone hp.nn) (show 0 < 2*d by positivity)

theorem pair_add (A B H : Q) : pair (A+B) H = pair A H + pair B H := by
  simp only [pair,dot,massQ,off,diff,Prod.fst_add,Prod.snd_add]
  ring

theorem add_allowance {A B : Q} (ha : 0 < allowance k A) (hb : 0 < allowance k B) :
    0 < allowance k (A+B) := by
  have h : allowance k (A+B) = allowance k A + allowance k B := by
    simp only [allowance,massQ,off,Prod.fst_add,Prod.snd_add,add_div]
    ring
  rw [h]
  exact add_pos ha hb

theorem gram_allowance (hp : pos p) (hk : 0 < k) : 0 < allowance k (gram p) :=
  add_allowance (column_allowance (hp (0,0)) (hp (1,0)) hk)
    (column_allowance (hp (0,1)) (hp (1,1)) hk)

theorem bias_allowance (hd : 0 < d) (k : ℝ) : 0 < allowance k (bias d) := by
  simp [allowance,bias,massQ,off,hd]

theorem table_bound (hp : pos p) (hk : 0 < k) (v : Tab) (H : Q) :
    2 * pair (velocity p v) H ≤ fisher p v + k * penalty p v + support k (gram p) H := by
  have h (j : Fin 2) :
      2 * pair (vel p v j) H ≤ ((v (0,j))^2/p (0,j)+(v (1,j))^2/p (1,j)) +
        k * cost p v j + support k (col p j) H :=
    column_bound (hp (0,j)) (hp (1,j)) hk _ _ H
  have ha (j : Fin 2) : 0 < allowance k (col p j) :=
    column_allowance (hp (0,j)) (hp (1,j)) hk
  rw [velocity,pair_add,penalty,gram,fisher,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  linarith only [support_add (ha 0) (ha 1) H,h 0,h 1]

end StrongAdditivity.Bloch
