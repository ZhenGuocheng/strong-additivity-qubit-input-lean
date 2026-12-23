import StrongAdditivity.LogIterations
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! # Borel measurability of continuous tests of the varying spectral measures -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Polynomial
variable {U : Type} [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]
    {X L : Type} [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
    {V Z : U → Matrix X L ℂ} {r : ℝ}

theorem measurable_spectral_poly (hv : Continuous V) (hz : Continuous Z)
    (h : ∀ x, RelativeGram (V x) (Z x) r) (p : ℝ[X]) :
    Measurable fun x => spectral (V x) (Z x) (fun z => p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add,spectral,SVDBasis.moment_add]
    exact hp.add hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial,spectral,SVDBasis.moment_scale]
    have hm := ((approximate_logIter hv hz n).pair hz).measurable
    have he (x) := spectral_power (h x) n
    simp only [spectral] at he
    simp only [he]
    exact measurable_const.mul hm

theorem approximate_poly {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ p : ℕ → ℝ[X], ∀ z : ℝ, Tendsto (fun k => (p k).eval z) atTop (𝓝 (f z)) := by
  choose p hp using fun k : ℕ => exists_polynomial_near_of_continuousOn (-(k:ℝ)) k f
    hf.continuousOn ((k:ℝ)+1)⁻¹ (by positivity)
  refine ⟨p,fun z => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (max |z| ε⁻¹)
  filter_upwards [eventually_ge_atTop m] with k hk
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (hm.trans_le (Nat.cast_le.mpr hk))
  rw [Real.dist_eq]
  exact (hp k z (abs_le.mp h₁.le)).trans
    ((inv_lt_comm₀ (by positivity) hε).mpr (by linarith))

theorem measurable_spectral (hv : Continuous V) (hz : Continuous Z)
    (h : ∀ x, RelativeGram (V x) (Z x) r) {f : ℝ → ℝ} (hf : Continuous f) :
    Measurable fun x => spectral (V x) (Z x) f := by
  obtain ⟨p,hp⟩ := approximate_poly hf
  apply measurable_of_tendsto_metrizable (fun n => measurable_spectral_poly hv hz h (p n))
  refine tendsto_pi_nhds.mpr fun x => ?_
  simp only [spectral,SVDBasis.moment]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hp _).mul_const _

end StrongAdditivity.IntegralProbe
