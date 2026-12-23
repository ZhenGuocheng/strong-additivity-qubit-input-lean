import StrongAdditivity.GainVariation
import Mathlib.Analysis.Convex.Deriv

/-! # Concavity on positive lines and removal of the spectral shift -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

def ray (p q : Slot → ℝ) (t : ℝ) := (1 - t) • p + t • q

variable {p q : Slot → ℝ} {t ε : ℝ}

theorem ray_moving (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (ht : t ∈ Ioo (0:ℝ) 1) :
    Moving (ray p q) (q-p) t := by
  intro i
  simp only [ray, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  refine ⟨?_,add_pos (mul_pos (sub_pos.mpr ht.2) (hp i)) (mul_pos ht.1 (hq i))⟩
  have hh := (((hasDerivAt_id' t).const_sub 1).mul_const (p i)).add
    ((hasDerivAt_id' t).mul_const (q i))
  convert! hh using 1
  ring

theorem ray_concave (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hε : 0 < ε) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (fun t => gainAt ε (ray p q t)) := by
  let v := fun t => movingSpeed ε (ray p q t) (q-p)
  have hf (t) (ht : t ∈ interior (Icc (0:ℝ) 1)) :=
    ray_moving hp hq (show t ∈ Ioo (0:ℝ) 1 by rwa [interior_Icc] at ht)
  have hv (t) (ht : t ∈ interior (Icc (0:ℝ) 1)) :
      HasDerivAt v (deriv v t) t ∧ deriv v t ≤ 0 := by
    obtain ⟨c,hc,hn⟩ := (hf t ht).curvature hε
    have hh : HasDerivAt v c t := hc
    rw [hh.deriv]
    exact ⟨hh,hn⟩
  exact concaveOn_of_hasDerivWithinAt2_nonpos (f' := v) (f'' := deriv v) (convex_Icc ..)
    (continuous_gainAt continuous_const (by unfold ray; fun_prop)).continuousOn
    (fun t ht => ((hf t ht).gain hε).hasDerivWithinAt)
    (fun t ht => (hv t ht).1.hasDerivWithinAt) (fun t ht => (hv t ht).2)

theorem interior_regularized (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hε : 0 < ε)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a • gainAt ε p + b • gainAt ε q ≤ gainAt ε (a • p + b • q) := by
  have hc := (ray_concave hp hq hε).2 (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) ha hb hab
  simpa only [ray, smul_eq_mul, mul_zero, mul_one, zero_add, sub_zero, one_smul,
    zero_smul, add_zero, sub_self, show 1 - b = a by linarith] using hc

theorem interior_concave (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a • gainAt 0 p + b • gainAt 0 q ≤ gainAt 0 (a • p + b • q) := by
  have ht (u : Slot → ℝ) : Tendsto (fun ε => gainAt ε u) (𝓝[>] 0) (𝓝 (gainAt 0 u)) :=
    (continuous_gainAt continuous_id continuous_const).continuousWithinAt
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds.smul (ht p)).add
      (tendsto_const_nhds.smul (ht q))) (ht (a • p + b • q))
    (eventually_mem_nhdsWithin.mono fun _ hε => interior_regularized hp hq hε ha hb hab)

end Six

end StrongAdditivity
