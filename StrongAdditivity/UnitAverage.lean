import StrongAdditivity.LogIntegral

/-! # Finite sums of continuous integrands on the unit interval -/

noncomputable section
namespace StrongAdditivity
open Set MeasureTheory

structure Averages (f : ℝ → ℝ) (x : ℝ) : Prop where
  cont : ContinuousOn f (Icc (0 : ℝ) 1)
  value : (∫ t in (0 : ℝ)..1, f t) = x

namespace Averages

variable {f g : ℝ → ℝ} {x y : ℝ}

theorem integrable (h : Averages f x) : IntervalIntegrable f volume 0 1 :=
  h.cont.intervalIntegrable_of_Icc zero_le_one

theorem mono (h : Averages f x) (k : Averages g y) (he : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ g t) :
    x ≤ y := by
  rw [← h.value, ← k.value]
  exact intervalIntegral.integral_mono_on zero_le_one h.integrable k.integrable he

theorem congr (h : Averages f x) (he : ∀ t ∈ Icc (0 : ℝ) 1, f t = g t) :
    Averages g x := by
  refine ⟨h.cont.congr (fun t ht => (he t ht).symm), ?_⟩
  rw [← h.value]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun t ht => (he t ht).symm

theorem const (x : ℝ) : Averages (fun _ => x) x :=
  ⟨continuousOn_const, by simp⟩

theorem add (h : Averages f x) (k : Averages g y) :
    Averages (fun t => f t + g t) (x + y) :=
  ⟨h.cont.add k.cont, by rw [intervalIntegral.integral_add h.integrable k.integrable, h.value, k.value]⟩

theorem sub (h : Averages f x) (k : Averages g y) :
    Averages (fun t => f t - g t) (x - y) :=
  ⟨h.cont.sub k.cont, by rw [intervalIntegral.integral_sub h.integrable k.integrable, h.value, k.value]⟩

theorem mul_const (h : Averages f x) (r : ℝ) : Averages (fun t => f t * r) (x * r) :=
  ⟨h.cont.mul continuousOn_const, by rw [intervalIntegral.integral_mul_const, h.value]⟩

theorem const_mul (h : Averages f x) (r : ℝ) : Averages (fun t => r * f t) (r * x) :=
  ⟨continuousOn_const.mul h.cont, by rw [intervalIntegral.integral_const_mul, h.value]⟩

theorem sum {I : Type} [Fintype I] {a : I → ℝ → ℝ} {b : I → ℝ}
    (h : ∀ i, Averages (a i) (b i)) :
    Averages (fun t => ∑ i, a i t) (∑ i, b i) := by
  refine ⟨continuousOn_finsetSum _ fun i _ => (h i).cont, ?_⟩
  rw [intervalIntegral.integral_finsetSum (f := a) (fun i _ => (h i).integrable)]
  exact Finset.sum_congr rfl fun i _ => (h i).value

theorem kernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Averages (logKernel a b) (dslope Real.log a b) :=
  ⟨cont_logKernel ha hb, integral_logKernel ha hb⟩

end Averages
end StrongAdditivity
