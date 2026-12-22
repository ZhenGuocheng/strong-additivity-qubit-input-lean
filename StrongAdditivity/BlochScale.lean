import StrongAdditivity.ScalarEnvelope

/-! # Homogeneity of the qubit and cell trace terms -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

variable {r : ℝ}

theorem rad_scale (hr : 0 ≤ r) (A : Q) : rad (r • A) = r * rad A := by
  change √((r * off A)^2 + (r * diff A)^2) = _
  rw [mul_pow,mul_pow,← mul_add,sqrt_mul (sq_nonneg r),sqrt_sq hr]
  rfl

theorem entropy_scale (hr : 0 ≤ r) (A : Q) :
    entropySum (r • A) = phi r * massQ A + r * entropySum A := by
  have hu : hi (r • A) = r * hi A := by
    rw [hi,rad_scale hr,hi,show massQ (r • A) = r * massQ A from rfl]
    ring
  have hl : lo (r • A) = r * lo A := by
    rw [lo,rad_scale hr,lo,show massQ (r • A) = r * massQ A from rfl]
    ring
  rw [entropySum,hu,hl,phi_mul,phi_mul,entropySum,← rad_sum A]
  ring

theorem root_scale (hr : 0 ≤ r) (a b : ℝ) :
    2 * √(r*a) * √(r*b) = r * (2*√a*√b) := by
  rw [sqrt_mul hr,sqrt_mul hr]
  linear_combination 2*√a*√b * sq_sqrt hr

theorem cap_scale (hr : 0 ≤ r) (a : Rows) : cap (r • a) = r * cap a :=
  root_scale hr _ _

theorem column_scale (hr : 0 ≤ r) (p q : ℝ) :
    column (r*p) (r*q) = r • column p q := by
  simp [column,root_scale hr,mul_add,mul_sub]

theorem gram_scale (hr : 0 ≤ r) (p : Tab) : gram (r • p) = r • gram p := by
  simp only [gram,col,Pi.smul_apply,smul_eq_mul,column_scale hr,smul_add]

theorem aux_scale (a : Rows) (t r : ℝ) : aux (r • a) (r*t) = r • aux a t := by
  simp [aux,mul_add,mul_sub]

theorem visible_zero (p : Tab) : visible p 0 = gram p := by
  rw [visible,show bias 0 = 0 by rw [bias,mul_zero]; rfl,add_zero]

theorem cells_scale (p : Tab) (r : ℝ) :
    cells (r • p) = phi r * massQ (gram p) + r * cells p := by
  have h : ∑ i, p i = massQ (gram p) := by
    simp only [Fintype.sum_prod_type,Fin.sum_univ_two,gram,col,column,massQ,Prod.fst_add]
    ring
  simp only [cells,Pi.smul_apply,smul_eq_mul,phi_mul,Finset.sum_add_distrib,← Finset.mul_sum,h]

theorem surplus_scale (hr : 0 ≤ r) (R : Q) (a : Rows) (t : ℝ) :
    surplus (r • R) (r • a) (r*t) = phi r * massQ R + r * surplus R a t := by
  rw [surplus,aux_scale,← smul_add,entropy_scale hr,entropy_scale hr,surplus,
    show massQ (aux a t + R) = massQ (aux a t) + massQ R from rfl]
  ring

end StrongAdditivity.Bloch
