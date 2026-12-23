import StrongAdditivity.LogApproximation
import StrongAdditivity.ParametricTest

/-! # Borel pairings and the averaged first derivative -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A B E U : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    [TopologicalSpace U] {K : U → I → Matrix B E ℂ}

omit [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] in
theorem combine_cont (hk : Continuous K) (Y : I → CMatrix A) :
    Continuous (fun x => combine (K x) Y) := by
  unfold combine
  refine continuous_finsetSum _ fun i _ => continuous_matrix fun j k => ?_
  exact (((continuous_apply i).comp hk).matrix_elem _ _).mul continuous_const

section
variable {q : U → I → ℝ}
    (ho : ∀ x, OrthogonalMap (K x) (q x)) (hb : ∀ x i, q x i ≤ 1)
    (hk : Continuous K) (Y D : I → CMatrix A)
include hk

theorem approx_left :
    ContinuousApprox (W := Matrix (B × A) (E × A) ℂ) (fun x => (⟨B,E,K x,q x,ho x,hb x⟩ : GainMap I).leftLog Y D) :=
  (ContinuousApprox.left (combine_cont hk Y) (combine_cont hk D)).sub
    (ContinuousApprox.fixed (combine_cont hk (fun i => logLeft (Y i) * D i)))

theorem approx_right :
    ContinuousApprox (W := Matrix (B × A) (E × A) ℂ) (fun x => (⟨B,E,K x,q x,ho x,hb x⟩ : GainMap I).rightLog Y D) :=
  (ContinuousApprox.right (combine_cont hk Y) (combine_cont hk D)).sub
    (ContinuousApprox.fixed (combine_cont hk (fun i => D i * logRight (Y i))))

theorem approx_residual :
    ContinuousApprox (W := Matrix (B × A) (E × A) ℂ) (fun x => (⟨B,E,K x,q x,ho x,hb x⟩ : GainMap I).residual Y D) := by
  simp_rw [GainMap.residual_eq]
  exact (approx_left ho hb hk Y D).sub (approx_right ho hb hk Y D)

end

theorem Test.vel [Nonempty I] [Nonempty A] (P : GainMap I → Prop) (Y Z : I → CMatrix A) :
    Test P (fun S => S.vel Y Z) := by
  constructor
  intro U _ _ _ _ B E _ _ _ _ K q ho hb hk hq hp
  let S : U → GainMap I := fun x => ⟨B,E,K x,q x,ho x,hb x⟩
  have hx : (fun x => (S x).vel Y Z) =
      (fun x => 2 * ip (combine (K x) Z) ((S x).leftLog Y Y)) := by
    funext x
    rw [GainMap.vel,gainVelocity,ip_comm]
    rfl
  constructor
  · change Measurable (fun x => (S x).vel Y Z)
    rw [hx]
    exact measurable_const.mul ((approx_left ho hb hk Y Y).pair (combine_cont hk Z)).measurable
  exact ⟨2 * (holderFactor I B * √(tupleMass Y+1) * √(tupleMass Z)),fun x => (S x).vel_bound Y Z⟩

end StrongAdditivity.IntegralProbe
