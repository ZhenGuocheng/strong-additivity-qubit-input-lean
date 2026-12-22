import StrongAdditivity.TableHessian
import StrongAdditivity.AuxiliaryInterval
import StrongAdditivity.VisibleVelocity

/-! # First and second variation along the stationary auxiliary path -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

def surplus (R : Q) (a : Rows) (t : ℝ) :=
  entropySum (aux a t + R) - entropySum (aux a t)
def gap (R : Q) (a : Rows) (t : ℝ) :=
  kappa (aux a t + R) - kappa (aux a t)

def value (d : ℝ) (D : Data) (t : ℝ) := surplus (visible D.1 d) D.2 t - cells D.1
def first (d : ℝ) (D E : Data) (t r : ℝ) :=
  pair (grad (aux D.2 t + visible D.1 d)) (aux E.2 r + velocity D.1 E.1) -
    pair (grad (aux D.2 t)) (aux E.2 r) - logCells D.1 E.1

structure Path (P : ℝ → Data) (E : Data) (s : ℝ) : Prop where
  table : LinearTable (fun y => (P y).1) E.1 s
  rows : ∀ i, HasDerivAt (fun y => (P y).2 i) (E.2 i) s

variable {P : ℝ → Data} {E : Data} {f : ℝ → ℝ} {s d r : ℝ}

theorem first_constant {D : Data} {t : ℝ} (h : gap (visible D.1 d) D.2 t = 0)
    (E : Data) (r : ℝ) : first d D E t r = first d D E t 0 := by
  rw [first,first,aux_split E.2 r]
  simp only [pair_sum,pair_ax,grad_kappa]
  rw [sub_eq_zero.mp h]
  ring

theorem Path.variation (h : Path P E s) (hf : HasDerivAt f r s) (hd : 0 < d)
    (hp : pos (P s).1) (ht : Reg (aux (P s).2 (f s))) :
    HasDerivAt (fun y => value d (P y) (f y)) (first d (P s) E (f s) r) s := by
  have hr := visible_reg hp hd
  have hw := ht.add hr.2.le hr.1.le
  have h1 := aux_path h.rows hf
  have h2 := h1.add (h.table.visible hp d)
  exact ((h2.entropy hw).sub (h1.entropy ht)).sub (h.table.cells hp)

theorem Path.curvature (h : Path P E s) (hf : HasDerivAt f r s) (hd : 0 < d)
    (hp : pos (P s).1) (ht : Reg (aux (P s).2 (f s)))
    (hk : gap (visible (P s).1 d) (P s).2 (f s) = 0) :
    ∃ b, HasDerivAt (fun y => first d (P y) E (f y) r) b s ∧ b ≤ 0 := by
  have hr := visible_reg hp hd
  have hw := ht.add hr.2.le hr.1.le
  have h1 := aux_path h.rows hf
  have h2 := h1.add (h.table.visible hp d)
  have h3 := (still (aux E.2 r) s).add (h.table.velocity hp)
  have h4 := second_entropy h2 h3 hw
  have h5 := second_entropy h1 (still (aux E.2 r) s) ht
  refine ⟨_,(h4.sub h5).sub (h.table.logCells hp),?_⟩
  have he := sub_eq_zero.mp hk
  change kappa (aux (P s).2 (f s) + visible (P s).1 d) = kappa (aux (P s).2 (f s)) at he
  rw [zero_add,pair_ax,grad_kappa,he,pair_zero]
  linarith only [hessian_bound hp hd ht he (aux E.2 r) E.1]

end StrongAdditivity.Bloch
