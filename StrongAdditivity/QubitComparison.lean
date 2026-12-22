import StrongAdditivity.BlochPlane

/-! # Inverse logarithmic forms at equal off-diagonal logarithms -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

def width (A : Q) := 2 * lm (hi A) (lo A)
def kappa (A : Q) := off A / width A
def reserve (A : Q) := denom (hi A) (lo A)
def base (A H : Q) :=
  massQ A * (massQ H ^ 2 + off H ^ 2 + diff H ^ 2) + 2 * massQ H * dot A H
def omega (A H : Q) := base A H - wedge A H ^ 2 / reserve A
def allowance (k : ℝ) (R : Q) := massQ R + off R/k
def support (k : ℝ) (R H : Q) := base R H - wedge R H ^ 2 / allowance k R

variable {A T R : Q} {k : ℝ}

theorem Reg.width_pos (h : Reg A) : 0 < width A :=
  mul_pos (by norm_num) (lm_pos h.pos h.lt)
theorem Reg.kappa_pos (h : Reg A) : 0 < kappa A := div_pos h.1 h.width_pos
theorem Reg.reserve_pos (h : Reg A) : 0 < reserve A := denom_pos h.pos h.lt
theorem Reg.off_div (h : Reg A) : off A / kappa A = width A := by
  rw [kappa,div_div_eq_mul_div]
  exact mul_div_cancel_left₀ _ h.1.ne'

theorem reserve_gap (ht : Reg T) (hr : cone R) (hw : Reg (T+R))
    (hk : kappa (T+R) = kappa T) :
    reserve T + allowance (kappa T) R ≤ reserve (T+R) := by
  obtain ⟨h1,h2⟩ := eigen_mono T hr
  have hc := correction_mono ht.pos ht.lt hw.lt h1 h2
  have ho := hw.off_div
  rw [hk,show off (T+R) = off T + off R from rfl,add_div,ht.off_div] at ho
  unfold width at ho
  rw [reserve,reserve,denom_eq ht.pos ht.lt,denom_eq hw.pos hw.lt,rad_sum,rad_sum,
    allowance,show massQ (T+R) = massQ T + massQ R from rfl]
  linarith

theorem weighted_sq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : a+b ≤ c) (u v : ℝ) :
    (u+v)^2/c ≤ u^2/a + v^2/b := by
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (add_pos ha hb) hc).trans ?_
  field_simp
  nlinarith only [sq_nonneg (b*u-a*v)]

theorem base_add (A B H : Q) : base (A+B) H = base A H + base B H := by
  simp only [base,dot,massQ,off,diff,Prod.fst_add,Prod.snd_add]
  ring

theorem wedge_add (A B H : Q) : wedge (A+B) H = wedge A H + wedge B H := by
  simp only [wedge,off,diff,Prod.fst_add,Prod.snd_add]
  ring

theorem support_add (ha : 0 < allowance k A) (hr : 0 < allowance k R) (H : Q) :
    support k A H + support k R H ≤ support k (A+R) H := by
  have he : allowance k (A+R) = allowance k A + allowance k R := by
    simp only [allowance,massQ,off,Prod.fst_add,Prod.snd_add,add_div]
    ring
  rw [support,support,support,base_add,wedge_add,he]
  linarith only [weighted_sq ha hr le_rfl (wedge A H) (wedge R H)]

theorem omega_difference (ht : Reg T) (hr : cone R) (hw : Reg (T+R))
    (hk : kappa (T+R) = kappa T) (hp : 0 < allowance (kappa T) R) (H : Q) :
    omega T H + support (kappa T) R H ≤ omega (T+R) H := by
  have h := reserve_gap ht hr hw hk
  rw [omega,omega,support,base_add,wedge_add]
  linarith only [weighted_sq ht.reserve_pos hp h (wedge T H) (wedge R H)]

end StrongAdditivity.Bloch
