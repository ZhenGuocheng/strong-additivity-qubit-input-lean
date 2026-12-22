import StrongAdditivity.PositiveSupport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Absolute continuity and differentiation with the maximizing projection fixed -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X E T H : CMatrix A} {s r L : ℝ}
variable {z b t w : ℝ}

def tau (X E : CMatrix A) (R : ℝ) := excess X E R⁻¹

theorem trace_lipschitz (hx : 0 ≤ X) (he : 0 ≤ E) :
    LipschitzOnWith E.trace.re.toNNReal
      (excess X E) (Ici 0) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro t ht u hu
  wlog h : u ≤ t generalizing t u
  · rw [dist_comm,dist_comm t]
    exact this _ hu _ ht (le_of_not_ge h)
  obtain ⟨ha,hb⟩ := excess_increment hx he hu h
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ha),abs_of_nonneg (sub_nonneg.mpr h)]
  rw [Real.coe_toNNReal _ ((nonneg_iff_posSemidef.mp he).trace_nonneg.1)]
  linarith

theorem tau_ac (hx : 0 ≤ X) (he : 0 ≤ E) {R : ℝ} (hr : 2 ≤ R) :
    AbsolutelyContinuousOnInterval (tau X E) 2 R := by
  have hp (x : ℝ) (h : x ∈ uIcc 2 R) : 0 < x := by
    rw [uIcc_of_le hr] at h
    exact lt_of_lt_of_le (by norm_num) h.1
  apply (trace_lipschitz hx he).comp_absolutelyContinuousOnInterval (g := fun x : ℝ => x⁻¹)
    (fun x h => inv_nonneg.mpr (hp x h).le)
  exact (contDiffOn_id.inv fun x h => (hp x h).ne').absolutelyContinuousOnInterval

theorem tau_derivative (hx : 0 ≤ X) (he : 0 ≤ E) {R : ℝ} (hr : 0 < R)
    {U : BasisU A} {d : A → ℝ} (hf : inFrame U (R⁻¹ • E-X) = realDiag d)
    (hd : DifferentiableAt ℝ (tau X E) R) :
    -R * deriv (tau X E) R = R⁻¹ * trPair (activeCut U d) E := by
  let P := activeCut U d
  let g := fun x : ℝ => x⁻¹ * trPair P E - trPair P X
  have h (x : ℝ) : g x = trPair P (x⁻¹ • E-X) := by rw [trPair_sub,trPair_smul]
  have hm : IsLocalMin (fun x => tau X E x - g x) R := by
    have hp : 0 ≤ P ∧ P ≤ 1 := active_effect U d
    filter_upwards [lt_mem_nhds hr] with x hx'
    change tau X E R - g R ≤ tau X E x - g x
    rw [h R,h x]
    change tau X E R - trPair (activeCut U d) _ ≤ _
    rw [active_exact hf]
    unfold tau excess
    rw [sub_self]
    exact sub_nonneg.mpr (minorant hp.1 hp.2
      ((nonneg_iff_posSemidef.mp (smul_nonneg (inv_nonneg.mpr hx'.le) he)).isHermitian.sub
        (nonneg_iff_posSemidef.mp hx).isHermitian))
  have hg : HasDerivAt g (-(R^2)⁻¹ * trPair P E) R := by
    simpa [g,div_eq_mul_inv] using! ((((hasDerivAt_id' R).inv hr.ne').mul_const
      (trPair P E)).sub_const (trPair P X))
  have hh := hm.hasDerivAt_eq_zero (hd.hasDerivAt.sub hg)
  rw [sub_eq_zero.mp hh]
  unfold P
  field_simp

end StrongAdditivity.IntegralProbe
