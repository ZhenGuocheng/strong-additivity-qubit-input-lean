import StrongAdditivity.IntegralChange

/-! # A dimension-independent modulus on the mass ball for the full objective -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {o : Ordering u}
    {a c : ℝ}
variable {Y W : I → CMatrix A} {p : ℝ}

def changeConstant (o : Ordering u) (hk : OrthogonalMap K (fun _ => 1))
    (C : CMatrix I) (p : ℝ) :=
  chargeBound o C 0 * 5 + mass (average o hk p) * (8 * Regulation.variationFactor I B)

def changeTail (u : Regulation I) (p : ℝ) :=
  u.ε * (Fintype.card I * (16 * (64/31*p^62)))

omit [DecidableEq I] in
theorem changeTail_limit (u : Regulation I) :
    Tendsto (changeTail u) (𝓝[>] 0) (𝓝 0) := by
  have he : Continuous (changeTail u) := by unfold changeTail; fun_prop
  have h : Tendsto (changeTail u) (𝓝[>] 0) (𝓝 (changeTail u 0)) := he.continuousWithinAt
  simpa [changeTail] using h

theorem change_estimate [Nonempty I] (o : Ordering u) (h : CycleData u K C a)
    (ha : a ≤ 1/2) (hp : 0 < p) (hp' : p ≤ 1)
    (hy : 0 < tupleMass Y) (hm : tupleMass Y ≤ 2) (hb : tupleMass W ≤ 2)
    (hw : tupleMass (W-Y) ≤ 1) :
    |objective o K C W - objective o K C Y| ≤
      changeConstant o h.regular.orthogonal C p * √(tupleMass (W-Y)) + changeTail u p := by
  have h₁ := average_change o h ha hp hp' hy hm hw
  unfold Change at h₁
  have h₂ := adjusted_change o 0 hp h.herm hm hw
  have h₃ := split (C := C) (c := 0) o h.regular.orthogonal hp Y
  have h₄ := split (C := C) (c := 0) o h.regular.orthogonal hp W
  have ht (Z : I → CMatrix A) (hz : tupleMass Z ≤ 2) :
      0 ≤ u.ε * (penalty u Z (Ioc 0 1) - penalty u Z (Ioc (cutoff p) 1)) ∧
      u.ε * (penalty u Z (Ioc 0 1) - penalty u Z (Ioc (cutoff p) 1)) ≤ changeTail u p := by
    have hv := penalty_tail u Z hp hp'
    refine ⟨mul_nonneg u.pos.le hv.1,mul_le_mul_of_nonneg_left (hv.2.trans ?_) u.pos.le⟩
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (by positivity)
  unfold changeConstant
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃,h₄,(ht Y hm).1,(ht Y hm).2,
    (ht W hb).1,(ht W hb).2]

end StrongAdditivity.IntegralProbe
