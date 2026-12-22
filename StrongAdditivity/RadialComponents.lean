import StrongAdditivity.BlochPlane

/-! # Orthogonal coordinates along a nonzero Bloch vector -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

def along (A V : Q) := dot A V / rad A
def across (A V : Q) := wedge A V / rad A
def up (A V : Q) := (massQ V + along A V)/2
def down (A V : Q) := (massQ V - along A V)/2

def reassemble (A : Q) (u v w : ℝ) : Q :=
  ((u+v)/2, (off A*((u-v)/2) - diff A*w)/rad A,
    (diff A*((u-v)/2) + off A*w)/rad A)

variable {A : Q}
theorem radial_dot (ha : 0 < rad A) (B C : Q) :
    along A B * along A C + across A B * across A C = dot B C := by
  rw [along,along,across,across,div_mul_div_comm,div_mul_div_comm,← add_div,
    split_dot,← sq,mul_div_cancel_left₀ _ (pow_ne_zero 2 ha.ne')]

theorem radial_sq (ha : 0 < rad A) (V : Q) :
    along A V ^ 2 + across A V ^ 2 = off V ^ 2 + diff V ^ 2 := by
  simpa only [dot,sq] using radial_dot ha V V

theorem radial_pair (ha : 0 < rad A) (V H : Q) :
    pair V H = up A V * (massQ H + along A H) + down A V * (massQ H - along A H) +
      across A V * across A H := by
  rw [pair,← radial_dot ha,up,down]
  ring

theorem along_reassemble (ha : 0 < rad A) (u v w : ℝ) :
    along A (reassemble A u v w) = (u-v)/2 := by
  change (off A * ((off A*((u-v)/2)-diff A*w)/rad A) +
    diff A * ((diff A*((u-v)/2)+off A*w)/rad A)) / rad A = _
  field_simp
  linear_combination (v-u) * rad_sq A

theorem across_reassemble (ha : 0 < rad A) (u v w : ℝ) :
    across A (reassemble A u v w) = w := by
  change (off A * ((diff A*((u-v)/2)+off A*w)/rad A) -
    diff A * ((off A*((u-v)/2)-diff A*w)/rad A)) / rad A = _
  field_simp
  linear_combination -2*w * rad_sq A

theorem reassemble_up (ha : 0 < rad A) (u v w : ℝ) :
    massQ (reassemble A u v w) + along A (reassemble A u v w) = u := by
  rw [along_reassemble ha]
  change (u+v)/2 + (u-v)/2 = u
  ring

theorem reassemble_down (ha : 0 < rad A) (u v w : ℝ) :
    massQ (reassemble A u v w) - along A (reassemble A u v w) = v := by
  rw [along_reassemble ha]
  change (u+v)/2 - (u-v)/2 = v
  ring

end StrongAdditivity.Bloch
