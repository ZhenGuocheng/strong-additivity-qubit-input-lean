import StrongAdditivity.SharedLog
import StrongAdditivity.VariationLevel

/-! # Growth of the constants in the relative logarithm estimates -/

noncomputable section
namespace StrongAdditivity.RelativeLog
open QIT Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

open IntegralProbe
variable {I : Type} [Fintype I] [Nonempty I] {s : DecayScale} {f : ℕ → ℝ} {a : ℝ}

theorem moderate_scale_log (s : DecayScale) : s.Moderate (fun j => Real.log (s.x j)) := by
  apply (DecayScale.Moderate.inv_scale s).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonpos (Real.log_nonpos (s.pos j).le (s.small j)),← Real.log_inv]
  exact (Real.log_le_sub_one_of_pos (inv_pos.mpr (s.pos j))).trans (by linarith)

theorem moderate_factor (I : Type) [Fintype I] [Nonempty I] (d : Level s)
    (ha : 0 < a) (hf : s.Moderate f) :
    s.Moderate (fun j => logFactor I (f j) (a*cutoff (d.rate j)) (s.x j)) := by
  have h₀ := DecayScale.Moderate.const s
  have hn := h₀ (Real.log (Fintype.card I))
  have ht := (h₀ (Real.log 2)).sub (moderate_scale_log s)
  have hl : s.Moderate (fun j => Real.log (d.rate j)) := by
    apply ((h₀ (-(6:ℝ)⁻¹)).mul d.moderate_window).mono
    refine Eventually.of_forall fun j => ?_
    rw [window,show -(6:ℝ)⁻¹ * -(6 * Real.log (d.rate j)) = Real.log (d.rate j) by ring]
  have hu := (h₀ (Real.log a)).add ((h₀ (128:ℕ)).mul hl)
  have hr := hn.add ((h₀ (Real.log ((Fintype.card I : ℝ)^2))).add (ht.sub hu))
  have hb := (h₀ (Fintype.card I)).mul (hf.mul (h₀ (8 * (1 + (Fintype.card I : ℝ)^2)))).sqrt
  apply ((hn.sub hr.neg).add (hb.add ht)).mono
  refine Eventually.of_forall fun j => ?_
  have hp := s.pos j
  have hq := d.pos j
  have hc : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  rw [logFactor,ratio,gramFactor,Real.log_inv,Real.log_mul hc.ne' (by unfold cutoff; positivity),
    Real.log_mul (pow_pos hc 2).ne' (by unfold cutoff; positivity),
    Real.log_div (by positivity) (mul_pos ha (cutoff_pos hq)).ne',
    Real.log_mul ha.ne' (cutoff_pos hq).ne',cutoff,
    show Real.log (d.rate j ^ 128) = (128:ℕ) * Real.log (d.rate j) by rw [Real.log_pow],
    Real.log_div (by norm_num) hp.ne']
  exact le_rfl

end StrongAdditivity.RelativeLog
