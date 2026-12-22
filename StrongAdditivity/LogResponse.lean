import StrongAdditivity.RadialComponents
import StrongAdditivity.QubitComparison

/-! # The qubit logarithm and its inverse quadratic form -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

def response (A V : Q) : Q :=
  reassemble A (up A V / hi A) (down A V / lo A) (across A V / width A)

def curvature (A V : Q) :=
  up A V ^ 2 / hi A + down A V ^ 2 / lo A + across A V ^ 2 / width A

variable {A : Q}

theorem omega_split (ha : Reg A) (H : Q) :
    omega A H = hi A * (massQ H + along A H)^2 + lo A * (massQ H - along A H)^2 +
      width A * across A H ^ 2 := by
  have h1 : dot A H = rad A * along A H := (mul_div_cancel₀ _ ha.rad_pos.ne').symm
  have h2 : wedge A H ^ 2 / reserve A =
      (massQ A - width A) * across A H ^ 2 := by
    rw [reserve,denom,rad_gap,rad_sum,← width,across,div_div_eq_mul_div,div_pow]
    ring
  rw [omega,base,h2,h1,add_assoc (massQ H ^ 2),← radial_sq ha.rad_pos,hi,lo]
  ring

theorem response_eval (ha : Reg A) (V : Q) :
    pair V (response A V) = curvature A V := by
  rw [radial_pair ha.rad_pos,response,reassemble_up ha.rad_pos,reassemble_down ha.rad_pos,
    across_reassemble ha.rad_pos,curvature]
  ring

theorem response_energy (ha : Reg A) (V : Q) :
    omega A (response A V) = curvature A V := by
  rw [omega_split ha,response,reassemble_up ha.rad_pos,reassemble_down ha.rad_pos,
    across_reassemble ha.rad_pos,curvature]
  have hs {a : ℝ} (ha : 0 < a) (b : ℝ) : a*(b/a)^2 = b^2/a := by field_simp
  rw [hs ha.upper,hs ha.pos,hs ha.width_pos]

theorem square_dual {a : ℝ} (ha : 0 < a) (b c : ℝ) : 2*b*c ≤ b^2/a + a*c^2 := by
  field_simp
  nlinarith only [sq_nonneg (b-a*c)]

theorem response_bound (ha : Reg A) (V H : Q) :
    2 * pair V H ≤ curvature A V + omega A H := by
  rw [radial_pair ha.rad_pos,omega_split ha,curvature]
  linarith only [square_dual ha.upper (up A V) (massQ H + along A H),
    square_dual ha.pos (down A V) (massQ H - along A H),
    square_dual ha.width_pos (across A V) (across A H)]

theorem curvature_positive (ha : Reg A) (V : Q) (hv : off V ≠ 0) :
    0 < curvature A V := by
  have hu := ha.upper
  have hl := ha.pos
  have hw := ha.width_pos
  rw [curvature]
  by_cases h : up A V = 0
  · by_cases h' : down A V = 0
    · have hn : across A V ≠ 0 := by
        intro he
        have hs := radial_sq ha.rad_pos V
        have ht : along A V = 0 := by unfold up at h; unfold down at h'; linarith
        rw [ht,he] at hs
        nlinarith [sq_pos_of_ne_zero hv,sq_nonneg (diff V)]
      positivity
    · positivity
  · positivity

end StrongAdditivity.Bloch
