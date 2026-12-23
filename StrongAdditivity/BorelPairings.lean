import StrongAdditivity.LogTests
import StrongAdditivity.ActiveLogs

/-! # Averaging the first and second spectral moments on the support -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {P : GainMap I → Prop} {f g : GainMap I → ℝ} {F H : Average I}
variable {Y : I → CMatrix A} {l r : ℝ}

namespace LogBounds
variable (h : LogBounds P Y l r) (D Z : I → CMatrix A)
include h

theorem left_test : Test P (fun S => ip (combine S.K Z) (S.leftLog Y D)) := by
  constructor
  intro U _ _ _ _ B E _ _ _ _ K q ho hb hk hq hp
  refine ⟨((approx_left ho hb hk Y D).pair (combine_cont hk Z)).measurable,
    √(tupleMass Z) * (l * √(tupleMass D)),fun x => ?_⟩
  exact (ip_bound _ _).trans (mul_le_mul ((ho x).HS_le (hb x) Z)
    (h.left _ (hp x) D) (HS_nonneg _) (Real.sqrt_nonneg _))

theorem right_test : Test P (fun S => ip (combine S.K Z) (S.rightLog Y D)) := by
  constructor
  intro U _ _ _ _ B E _ _ _ _ K q ho hb hk hq hp
  refine ⟨((approx_right ho hb hk Y D).pair (combine_cont hk Z)).measurable,
    √(tupleMass Z) * (r * √(tupleMass D)),fun x => ?_⟩
  exact (ip_bound _ _).trans (mul_le_mul ((ho x).HS_le (hb x) Z)
    (h.right _ (hp x) D) (HS_nonneg _) (Real.sqrt_nonneg _))

theorem residual_test : Test P (fun S => ip (combine S.K Z) (S.residual Y D)) := by
  simp_rw [GainMap.residual_eq,ip_sub]
  exact (h.left_test D Z).sub (h.right_test D Z)

theorem square_test : Test P (fun S => hsSq (S.residual Y D)) := by
  constructor
  intro U _ _ _ _ B E _ _ _ _ K q ho hb hk hq hp
  refine ⟨(approx_residual ho hb hk Y D).square.measurable,
    (l * √(tupleMass D) + r * √(tupleMass D)) ^ 2,fun x => ?_⟩
  rw [abs_of_nonneg (hsSq_nonneg _),← HS_sq,GainMap.residual_eq]
  exact pow_le_pow_left₀ (HS_nonneg _) ((HS_sub _ _).trans
    (add_le_add (h.left _ (hp x) D) (h.right _ (hp x) D))) 2

theorem integrated_test (R : ℝ) : Test P (fun S => S.integratedTerm Y D R) := by
  exact ((((h.square_test D).div 2).add (h.residual_test D (omegaBlocks Y D))).add
    ((h.residual_test D D).scale R)).add ((h.right_test D D).scale (2*R))

theorem integrated_formula (R : ℝ) (hh : Functional P F) :
    F (fun S => S.integratedTerm Y D R) =
      F (fun S => hsSq (S.residual Y D)) / 2 +
      F (fun S => ip (combine S.K (omegaBlocks Y D)) (S.residual Y D)) +
      R * F (fun S => ip (combine S.K D) (S.residual Y D)) +
      2*R * F (fun S => ip (combine S.K D) (S.rightLog Y D)) := by
  have ht := (h.square_test D).div 2
  have hs := h.residual_test D (omegaBlocks Y D)
  have hd := (h.residual_test D D).scale R
  unfold GainMap.integratedTerm
  rw [hh.add ((ht.add hs).add hd) ((h.right_test D D).scale (2*R)),
    hh.add (ht.add hs) hd,hh.add ht hs,hh.scale,hh.scale,hh.div]

end LogBounds

end StrongAdditivity.IntegralProbe
