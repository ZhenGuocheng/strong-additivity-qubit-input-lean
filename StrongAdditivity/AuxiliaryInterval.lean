import StrongAdditivity.BlochTable
import StrongAdditivity.ColumnDerivatives

/-! # The feasible interval with prescribed auxiliary diagonal -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

def aux (a : Rows) (t : ℝ) : Q := (a 0+a 1,t,a 0-a 1)
def cap (a : Rows) := 2*√(a 0)*√(a 1)
def good (a : Rows) := ∀ i, 0 < a i
def interiorData (D : Data) := pos D.1 ∧ good D.2

variable {a : Rows} {t : ℝ}

theorem good.nn (h : good a) : 0 ≤ a := fun i => (h i).le

theorem cap_nn (a : Rows) : 0 ≤ cap a := by unfold cap; positivity

theorem good.cap_pos (h : good a) : 0 < cap a := column_pos (h 0) (h 1)

theorem cap_sq (h : 0 ≤ a) : cap a ^ 2 = 4*a 0*a 1 := by
  rw [cap,mul_pow,mul_pow,sq_sqrt (h 0),sq_sqrt (h 1)]
  ring

theorem aux_gap (h : 0 ≤ a) (t : ℝ) :
    massQ (aux a t)^2 - rad (aux a t)^2 = cap a^2 - t^2 := by
  rw [rad_sq,cap_sq h]
  simp only [aux,massQ,off,diff]
  ring

theorem aux_cone (h : 0 ≤ a) (ht : t ∈ Icc 0 (cap a)) : cone (aux a t) := by
  refine le_of_sq_le_sq ?_ (add_nonneg (h 0) (h 1))
  linarith only [aux_gap h t,pow_le_pow_left₀ ht.1 ht.2 2]

theorem aux_reg (h : good a) (ht : t ∈ Ioo 0 (cap a)) : Reg (aux a t) := by
  refine ⟨ht.1,?_⟩
  have he := sq_lt_sq' (show -cap a < t by linarith [ht.1,h.cap_pos]) ht.2
  have hn : 0 < massQ (aux a t) := add_pos (h 0) (h 1)
  exact lt_of_not_ge fun hl => by linarith only [he,aux_gap h.nn t,pow_le_pow_left₀ hn.le hl 2]

theorem aux_end (h : 0 ≤ a) : lo (aux a (cap a)) = 0 := by
  have hm : 0 ≤ massQ (aux a (cap a)) := add_nonneg (h 0) (h 1)
  have hr := rad_nn (aux a (cap a))
  have he := aux_gap h (cap a)
  have hx : massQ (aux a (cap a)) = rad (aux a (cap a)) := by nlinarith
  rw [lo,hx,sub_self,zero_div]

theorem aux_moves (a : Rows) (t : ℝ) : Moves (aux a) (0,1,0) t :=
  ⟨hasDerivAt_const _ _,hasDerivAt_id' _,hasDerivAt_const _ _⟩

theorem aux_path {b : ℝ → Rows} {w : Rows} {f : ℝ → ℝ} {r : ℝ}
    (hb : ∀ i, HasDerivAt (fun s => b s i) (w i) t) (hf : HasDerivAt f r t) :
    Moves (fun s => aux (b s) (f s)) (aux w r) t :=
  ⟨(hb 0).add (hb 1),hf,(hb 0).sub (hb 1)⟩

theorem aux_split (a : Rows) (t : ℝ) : aux a t = aux a 0 + ((0,t,0) : Q) := by
  simp [aux,Prod.mk_add_mk]

end StrongAdditivity.Bloch
