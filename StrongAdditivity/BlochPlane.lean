import StrongAdditivity.MeanSlope
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-! # Real qubit coordinates and spectral gaps -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

/-- The entries are the trace, twice the real off-diagonal, and the diagonal difference. -/
abbrev Q := ℝ × ℝ × ℝ

def massQ (A : Q) := A.1
def off (A : Q) := A.2.1
def diff (A : Q) := A.2.2
def dot (A B : Q) := off A * off B + diff A * diff B
def wedge (A B : Q) := off A * diff B - diff A * off B
def pair (A B : Q) := massQ A * massQ B + dot A B
def rad (A : Q) := √(off A ^ 2 + diff A ^ 2)
def hi (A : Q) := (massQ A + rad A) / 2
def lo (A : Q) := (massQ A - rad A) / 2
def cone (A : Q) := rad A ≤ massQ A
def Reg (A : Q) := 0 < off A ∧ rad A < massQ A

variable {A B : Q}

theorem rad_nn (A : Q) : 0 ≤ rad A := sqrt_nonneg _
theorem rad_sq (A : Q) : rad A ^ 2 = off A ^ 2 + diff A ^ 2 := sq_sqrt (by positivity)
theorem rad_gap (A : Q) : hi A - lo A = rad A := by unfold hi lo; ring
theorem rad_sum (A : Q) : hi A + lo A = massQ A := by unfold hi lo; ring

theorem Reg.rad_pos (h : Reg A) : 0 < rad A :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos h.1) (sq_nonneg _))

theorem Reg.pos (h : Reg A) : 0 < lo A := half_pos (sub_pos.mpr h.2)
theorem Reg.lt (h : Reg A) : lo A < hi A := sub_pos.mp ((rad_gap A).symm ▸ h.rad_pos)
theorem Reg.upper (h : Reg A) : 0 < hi A := h.pos.trans h.lt
theorem Reg.mass (h : Reg A) : 0 < massQ A := h.rad_pos.trans h.2

theorem split_dot (A B C : Q) :
    dot A B * dot A C + wedge A B * wedge A C = rad A ^ 2 * dot B C := by
  rw [rad_sq]
  unfold dot wedge
  ring

theorem split_sq (A B : Q) :
    dot A B ^ 2 + wedge A B ^ 2 = rad A ^ 2 * rad B ^ 2 := by
  rw [sq,sq,split_dot,rad_sq B]
  simp only [dot,sq]

theorem abs_dot (A B : Q) : |dot A B| ≤ rad A * rad B := by
  apply le_of_sq_le_sq _ (mul_nonneg (rad_nn _) (rad_nn _))
  rw [sq_abs,mul_pow,← split_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem rad_triangle (A B : Q) : rad (A+B) ≤ rad A + rad B := by
  apply le_of_sq_le_sq _ (add_nonneg (rad_nn _) (rad_nn _))
  have h := (le_abs_self _).trans (abs_dot A B)
  rw [rad_sq,add_sq,rad_sq,rad_sq]
  simp only [off,diff,Prod.fst_add,Prod.snd_add,dot] at h ⊢
  linarith

theorem rad_reverse (A B : Q) : rad A ≤ rad (A+B) + rad B := by
  have he : rad (-B) = rad B := by simp [rad,off,diff]
  simpa only [he,add_neg_cancel_right] using rad_triangle (A+B) (-B)

theorem cone.add (ha : cone A) (hb : cone B) : cone (A+B) :=
  (rad_triangle A B).trans (add_le_add ha hb)

theorem Reg.add (ha : Reg A) (hb : cone B) (hx : 0 ≤ off B) : Reg (A+B) :=
  ⟨add_pos_of_pos_of_nonneg ha.1 hx,(rad_triangle A B).trans_lt (add_lt_add_of_lt_of_le ha.2 hb)⟩

theorem eigen_mono (A : Q) (hb : cone B) :
    hi A ≤ hi (A+B) ∧ lo A ≤ lo (A+B) := by
  have h : massQ (A+B) = massQ A + massQ B := rfl
  unfold hi lo
  rw [h]
  unfold cone at hb
  constructor <;> linarith [rad_triangle A B,rad_reverse A B]

end StrongAdditivity.Bloch
