import StrongAdditivity.QubitComparison

/-! # The column inequality by completing three squares -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

def point (s t : ℝ) : Q := (s^2+t^2,2*s*t,s^2-t^2)
def motion (s t u v : ℝ) : Q := (s*u+t*v,t*u+s*v,s*u-t*v)
def bend (s t u v : ℝ) := (t*u-s*v)^2/(2*s*t)

theorem column_residual {s t k : ℝ} (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (a b c : ℝ) :
    (t*a-s*b+c)^2 / allowance k (point s t) ≤ a^2+b^2+k*(c^2/(2*s*t)) := by
  have hw : 0 < 2*s*t/k := by positivity
  have h : s^2+t^2 + 2*s*t/k ≤ allowance k (point s t) := le_rfl
  have hl := weighted_sq (show 0 < s^2+t^2 by positivity) hw h (t*a-s*b) c
  have he := weighted_sq (sq_pos_of_pos hs) (sq_pos_of_pos ht) le_rfl (-(s*b)) (t*a)
  rw [show -(s*b)+t*a = t*a-s*b by ring] at he
  rw [show (-(s*b))^2/s^2 = b^2 by field_simp,
    show (t*a)^2/t^2 = a^2 by field_simp] at he
  rw [show c^2/(2*s*t/k) = k*(c^2/(2*s*t)) by field_simp] at hl
  linarith

theorem point_bound {s t k : ℝ} (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (u v : ℝ) (H : Q) :
    2 * pair (motion s t u v) H ≤
      (u^2+v^2) + k * bend s t u v + support k (point s t) H := by
  let a := s*(massQ H+diff H) + t*off H - u
  let b := t*(massQ H-diff H) + s*off H - v
  have hw : wedge (point s t) H = t*a-s*b+(t*u-s*v) := by
    simp only [wedge,point,a,b,massQ,off,diff]
    ring
  have he : base (point s t) H - 2 * pair (motion s t u v) H + (u^2+v^2) = a^2+b^2 := by
    simp only [base,pair,dot,point,motion,a,b,massQ,off,diff]
    ring
  have hl := column_residual hs ht hk a b (t*u-s*v)
  rw [← hw,← he] at hl
  rw [support,bend]
  linarith only [hl]

def column (p q : ℝ) : Q := (p+q,2*√p*√q,p-q)
def changeCol (p q a b : ℝ) := motion (√p) (√q) (a/√p) (b/√q)
def loss (p q a b : ℝ) := bend (√p) (√q) (a/√p) (b/√q)

theorem column_point {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    column p q = point (√p) (√q) := by
  simp [column,point,Real.sq_sqrt hp,Real.sq_sqrt hq]

theorem column_bound {p q k : ℝ} (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (a b : ℝ) (H : Q) :
    2 * pair (changeCol p q a b) H ≤
      (a^2/p+b^2/q) + k * loss p q a b + support k (column p q) H := by
  rw [column_point hp.le hq.le]
  have h := point_bound (sqrt_pos.mpr hp) (sqrt_pos.mpr hq) hk (a/√p) (b/√q) H
  rw [div_pow,div_pow,sq_sqrt hp.le,sq_sqrt hq.le] at h
  exact h

theorem point_rad (s t : ℝ) : rad (point s t) = s^2+t^2 := by
  rw [rad,point]
  change √((2*s*t)^2 + (s^2-t^2)^2) = _
  rw [show (2*s*t)^2 + (s^2-t^2)^2 = (s^2+t^2)^2 by ring,sqrt_sq (by positivity)]

theorem column_cone {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : cone (column p q) := by
  rw [column_point hp hq,cone,point_rad]
  exact le_rfl

theorem column_nn (p q : ℝ) : 0 ≤ off (column p q) := by
  change 0 ≤ 2*√p*√q
  positivity

theorem column_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < off (column p q) := by
  change 0 < 2*√p*√q
  positivity

theorem column_allowance {p q k : ℝ} (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) :
    0 < allowance k (column p q) :=
  add_pos (add_pos hp hq) (div_pos (column_pos hp hq) hk)

end StrongAdditivity.Bloch
