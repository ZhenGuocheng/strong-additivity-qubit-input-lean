import StrongAdditivity.ColumnDerivatives
import StrongAdditivity.QubitEntropy

/-! # Differentiation along an affine path of tables -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

def cells (p : Tab) := ∑ i, phi (p i)
def logCells (p v : Tab) := ∑ i, (log (p i)+1)*v i

structure LinearTable (P : ℝ → Tab) (v : Tab) (t : ℝ) : Prop where
  atCell : ∀ i, HasDerivAt (fun s => P s i) (v i) t

variable {P : ℝ → Tab} {v : Tab} {t : ℝ}

theorem LinearTable.dcol (h : LinearTable P v t) (hp : pos (P t)) (j : Fin 2) :
    Moves (fun s => col (P s) j) (vel (P t) v j) t :=
  column_moves (hp (0,j)) (hp (1,j)) (h.atCell (0,j)) (h.atCell (1,j))

theorem LinearTable.visible (h : LinearTable P v t) (hp : pos (P t)) (d : ℝ) :
    Moves (fun s => Bloch.visible (P s) d) (velocity (P t) v) t := by
  have he := ((h.dcol hp 0).add (h.dcol hp 1)).add (still (bias d) t)
  rw [add_zero] at he
  exact he

theorem LinearTable.vel (h : LinearTable P v t) (hp : pos (P t)) (j : Fin 2) :
    Moves (fun s => Bloch.vel (P s) v j) (0,-cost (P t) v j,0) t :=
  velocity_moves (hp (0,j)) (hp (1,j)) (h.atCell (0,j)) (h.atCell (1,j))

theorem LinearTable.velocity (h : LinearTable P v t) (hp : pos (P t)) :
    Moves (fun s => Bloch.velocity (P s) v) (0,-penalty (P t) v,0) t := by
  have he := (h.vel hp 0).add (h.vel hp 1)
  rw [show ((0,-cost (P t) v 0,0) : Q) + (0,-cost (P t) v 1,0) =
      (0,-penalty (P t) v,0) by simp [penalty,Prod.mk_add_mk,add_comm]] at he
  exact he

theorem LinearTable.cells (h : LinearTable P v t) (hp : pos (P t)) :
    HasDerivAt (fun s => Bloch.cells (P s)) (logCells (P t) v) t := by
  exact HasDerivAt.fun_sum (A := fun i s => phi (P s i)) (A' := fun i => (log (P t i)+1)*v i)
    fun i _ => by
      have he := HasDerivAt.comp (h := fun s => P s i) t (deriv_phi (hp i)) (h.atCell i)
      exact he

theorem LinearTable.logCells (h : LinearTable P v t) (hp : pos (P t)) :
    HasDerivAt (fun s => Bloch.logCells (P s) v) (fisher (P t) v) t := by
  apply HasDerivAt.fun_sum (A := fun i s => (log (P s i)+1)*v i) (A' := fun i => (v i)^2/P t i)
  intro i _
  convert! ((((h.atCell i).log (hp i).ne').add_const 1).mul_const (v i)) using 1
  ring

end StrongAdditivity.Bloch
