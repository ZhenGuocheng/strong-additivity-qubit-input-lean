import StrongAdditivity.TestFunctional

/-! # Averaging the two-copy increment before and after integration -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {P : GainMap I → Prop} {f g : GainMap I → ℝ} {F H : Average I}

variable (Y D : I → CMatrix A) (k R : ℝ)

theorem Test.flux (P : GainMap I → Prop) (t : ℝ) :
    Test P (fun S => S.flux Y D k t) :=
  ((Test.value P (trialTuple Y D (copyScale t) k)).sub
    ((Test.value P Y).scale (1+Real.exp t))).div (k^2)

theorem Test.area (P : GainMap I → Prop) : Test P (fun S => S.area Y D k R) := by
  constructor
  intro U _ _ _ _ B E _ _ _ _ K q ho hb hk hq hp
  let T : Trial I A := ⟨Y,D,0,k,0,R,0⟩
  let S : U → GainMap I := fun x => ⟨B,E,K x,q x,ho x,hb x⟩
  have hj : Joint S := joint_coefficients K q ho hb hk hq
  apply BoundedTest.of_continuous
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x t => (S x).flux Y D k t) (Joint.flux hj T) (-R) R

theorem Functional.flux (h : Functional P F) (t : ℝ) :
    F (fun S => S.flux Y D k t) = (value F (trialTuple Y D (copyScale t) k) -
      (1+Real.exp t) * value F Y) / k^2 := by
  unfold GainMap.flux
  rw [h.div,h.sub (Test.value _ _) ((Test.value _ _).scale _),h.scale]
  rfl

theorem average_area (h : Functional P F) (he : Exact F) (hr : 0 ≤ R) :
    IntervalIntegrable (fun t => F (fun S => S.flux Y D k t)) volume (-R) R ∧
    F (fun S => S.area Y D k R) = ∫ t in (-R)..R, F (fun S => S.flux Y D k t) := by
  let T : Trial I A := ⟨Y,D,0,k,0,R,0⟩
  have ht (t : ℝ) : F (fun S => S.flux Y D k t) = T.flux F t := h.flux Y D k t
  simp_rw [ht]
  obtain ⟨hi,hh⟩ := he T hr
  refine ⟨hi,?_⟩
  have ht' : T.test = fun S => 2 * S.area Y D k R := by
    funext S
    simp only [T,Trial.test,zero_add,div_zero,add_zero]
  rw [ht',h.scale] at hh
  simp only [Trial.result,T,zero_add,zero_mul,div_zero,add_zero] at hh
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hh

end StrongAdditivity.IntegralProbe
