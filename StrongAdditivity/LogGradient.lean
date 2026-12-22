import StrongAdditivity.BlochVelocity

/-! # A differentiable gradient for a real qubit -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

def logHalf (A : Q) := (log (hi A) - log (lo A))/2
def grad (A : Q) : Q := ((log (hi A)+log (lo A))/2+1,
  off A / rad A * logHalf A,diff A / rad A * logHalf A)

theorem width_inv (A : Q) : (width A)⁻¹ = logHalf A / rad A := by
  rw [width,lm,rad_gap,mul_inv,inv_div,logHalf]
  ring

theorem grad_kappa (A : Q) : off (grad A) = kappa A := by
  change off A / rad A * logHalf A = _
  rw [kappa,div_eq_mul_inv (off A) (width A),width_inv]
  ring

theorem pair_grad (A V : Q) :
    pair (grad A) V = (log (hi A)+1)*up A V + (log (lo A)+1)*down A V := by
  rw [pair,up,down,along,dot,dot]
  change ((log (hi A)+log (lo A))/2+1) * massQ V +
    (off A / rad A * logHalf A * off V + diff A / rad A * logHalf A * diff V) = _
  rw [logHalf]
  ring

variable {F : ℝ → Q} {V : Q} {t : ℝ}

theorem Moves.unit_off (h : Moves F V t) (ha : Reg (F t)) :
    HasDerivAt (fun s => off (F s) / rad (F s))
      (-diff (F t) * across (F t) V / rad (F t)^2) t := by
  have hd := h.x.div (h.radius ha.rad_pos) ha.rad_pos.ne'
  convert! hd using 1
  rw [along,across,dot,wedge]
  have h0 := ha.rad_pos
  field_simp
  linear_combination -off V * rad_sq (F t)

theorem Moves.unit_diff (h : Moves F V t) (ha : Reg (F t)) :
    HasDerivAt (fun s => diff (F s) / rad (F s))
      (off (F t) * across (F t) V / rad (F t)^2) t := by
  have hd := h.z.div (h.radius ha.rad_pos) ha.rad_pos.ne'
  convert! hd using 1
  rw [along,across,dot,wedge]
  have h0 := ha.rad_pos
  field_simp
  linear_combination -diff V * rad_sq (F t)

theorem Moves.grad (h : Moves F V t) (ha : Reg (F t)) :
    Moves (fun s => Bloch.grad (F s)) (response (F t) V) t := by
  have hu := (h.hi ha.rad_pos).log ha.upper.ne'
  have hl := (h.lo ha.rad_pos).log ha.pos.ne'
  have he : HasDerivAt (fun s => logHalf (F s))
      ((up (F t) V / Bloch.hi (F t) - down (F t) V / Bloch.lo (F t))/2) t :=
    (hu.sub hl).div_const 2
  constructor
  · exact ((hu.add hl).div_const 2).add_const 1
  · convert! (h.unit_off ha).mul he using 1
    simp only [response,reassemble,off,div_eq_mul_inv,width_inv]
    ring
  · convert! (h.unit_diff ha).mul he using 1
    simp only [response,reassemble,diff,div_eq_mul_inv,width_inv]
    ring

theorem Moves.kappa (h : Moves F V t) (ha : Reg (F t)) :
    HasDerivAt (fun s => Bloch.kappa (F s)) (off (response (F t) V)) t := by
  simpa only [grad_kappa] using (h.grad ha).x

end StrongAdditivity.Bloch
