import StrongAdditivity.ParametricTest

/-! # Linearity and order of the averages on bounded Borel tests -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I : Type} [DecidableEq I] {P : GainMap I → Prop} {f g : GainMap I → ℝ}
    {F H : Average I}

structure Functional (P : GainMap I → Prop) (F : Average I) : Prop where
  add : ∀ {f g}, Test P f → Test P g → F (fun S => f S + g S) = F f + F g
  scale : ∀ (f : GainMap I → ℝ) (c : ℝ), F (fun S => c * f S) = c * F f
  mono : ∀ {f g}, Test P f → Test P g → (∀ S, P S → f S ≤ g S) → F f ≤ F g

namespace Functional
variable (h : Functional P F)
include h

theorem const (c : ℝ) : F (fun _ => c) = c * mass F := by
  simpa only [mul_one,mass] using h.scale (fun _ => 1) c

theorem mass_nonneg : 0 ≤ mass F := by
  simpa only [h.const,zero_mul,one_mul] using
    h.mono (Test.const _ 0) (Test.const _ 1) (fun _ _ => zero_le_one)

theorem div (f : GainMap I → ℝ) (c : ℝ) : F (fun S => f S / c) = F f / c := by
  simpa only [div_eq_inv_mul] using h.scale f c⁻¹

theorem sub (hf : Test P f) (hg : Test P g) : F (fun S => f S - g S) = F f - F g := by
  have ht := h.add hf (hg.scale (-1))
  rw [h.scale] at ht
  simpa only [neg_one_mul,sub_eq_add_neg] using ht

theorem congr (hf : Test P f) (hg : Test P g) (he : ∀ S, P S → f S = g S) : F f = F g :=
  le_antisymm (h.mono hf hg fun S hs => (he S hs).le)
    (h.mono hg hf fun S hs => (he S hs).ge)

theorem bound (hf : Test P f) {c : ℝ} (hb : ∀ S, P S → |f S| ≤ c) : |F f| ≤ c * mass F := by
  have hx := h.mono (Test.const _ (-c)) hf fun S hs => (abs_le.mp (hb S hs)).1
  have hy := h.mono hf (Test.const _ c) fun S hs => (abs_le.mp (hb S hs)).2
  rw [h.const,neg_mul] at hx
  rw [h.const] at hy
  exact abs_le.mpr ⟨hx,hy⟩

theorem compare (hf : Test P f) (hg : Test P g) {c : ℝ}
    (hb : ∀ S, P S → |f S - g S| ≤ c) : |F f - F g| ≤ c * mass F := by
  rw [← h.sub hf hg]
  exact h.bound (hf.sub hg) hb

theorem plus (k : Functional P H) : Functional P (fun f => F f + H f) := by
  constructor
  · intro f g hf hg
    rw [h.add hf hg,k.add hf hg]
    ring
  · intro f c
    rw [h.scale,k.scale,mul_add]
  · intro f g hf hg he
    exact add_le_add (h.mono hf hg he) (k.mono hf hg he)

theorem times {b : ℝ} (hb : 0 ≤ b) : Functional P (fun f => b * F f) := by
  constructor
  · intro f g hf hg
    rw [h.add hf hg,mul_add]
  · intro f c
    rw [h.scale,mul_left_comm]
  · intro f g hf hg he
    exact mul_le_mul_of_nonneg_left (h.mono hf hg he) hb
end Functional

theorem functional_point {S : GainMap I} (hp : P S) : Functional P (fun f => f S) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ he => he S hp⟩

theorem functional_sum {L : Type} (t : Finset L) (A : L → Average I)
    (ha : ∀ i, Functional P (A i)) : Functional P (fun f => ∑ i ∈ t, A i f) := by
  constructor
  · intro f g hf hg
    simp only [(ha _).add hf hg,Finset.sum_add_distrib]
  · intro f c
    simp only [(ha _).scale,Finset.mul_sum]
  · intro f g hf hg he
    exact Finset.sum_le_sum fun i _ => (ha i).mono hf hg he

theorem functional_integrate {U X : Type} [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {w : X → ℝ} {p : X → U} {S : U → GainMap I}
    (hs : Parameters P S) (hh : ∀ x, P (S x)) (hw : Integrable w μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ w x) (hp : Continuous p) :
    Functional P (integrate μ w p S) := by
  constructor
  · intro f g hf hg
    simp only [integrate,mul_add]
    exact integral_add ((hs hf).product hw hp) ((hs hg).product hw hp)
  · intro f c
    unfold integrate
    simp only [mul_left_comm (w _) c,integral_const_mul]
  · intro f g hf hg he
    exact integral_mono_ae ((hs hf).product hw hp) ((hs hg).product hw hp)
      (hn.mono fun x hx => mul_le_mul_of_nonneg_left (he _ (hh _)) hx)

end StrongAdditivity.IntegralProbe
