import StrongAdditivity.BoundedTest

/-! # Scalar tests on compact families with a fixed support condition -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I : Type} [DecidableEq I] {P : GainMap I → Prop} {f g : GainMap I → ℝ}

structure Test (P : GainMap I → Prop) (f : GainMap I → ℝ) : Prop where
  check : ∀ {U : Type} [TopologicalSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (K : U → I → Matrix B E ℂ) (q : U → I → ℝ)
    (ho : ∀ x, OrthogonalMap (K x) (q x)) (hb : ∀ x i, q x i ≤ 1),
    Continuous K → Continuous q → (∀ x, P ⟨B,E,K x,q x,ho x,hb x⟩) →
      BoundedTest fun x => f ⟨B,E,K x,q x,ho x,hb x⟩

namespace Test

theorem const (P : GainMap I → Prop) (c : ℝ) : Test P (fun _ => c) := by
  constructor
  intro U _ _ _ _ B E _ _ _ _ K q ho hb hk hq hp
  exact BoundedTest.const _

theorem add (hf : Test P f) (hg : Test P g) : Test P (fun S => f S + g S) := by
  constructor
  intro U _ _ _ _ B E _ _ _ _ K q ho hb hk hq hp
  exact (hf.check K q ho hb hk hq hp).add (hg.check K q ho hb hk hq hp)

theorem sub (hf : Test P f) (hg : Test P g) : Test P (fun S => f S - g S) := by
  constructor
  intro U _ _ _ _ B E _ _ _ _ K q ho hb hk hq hp
  exact (hf.check K q ho hb hk hq hp).sub (hg.check K q ho hb hk hq hp)

theorem scale (hf : Test P f) (c : ℝ) : Test P (fun S => c * f S) := by
  constructor
  intro U _ _ _ _ B E _ _ _ _ K q ho hb hk hq hp
  exact (hf.check K q ho hb hk hq hp).scale _

theorem div (hf : Test P f) (c : ℝ) : Test P (fun S => f S / c) := by
  simpa only [div_eq_inv_mul] using hf.scale c⁻¹

theorem congr (hf : Test P f) (he : ∀ S, P S → f S = g S) : Test P g := by
  constructor
  intro U _ _ _ _ B E _ _ _ _ K q ho hb hk hq hp
  have h := hf.check K q ho hb hk hq hp
  have eq : (fun x => f ⟨B,E,K x,q x,ho x,hb x⟩) = fun x => g ⟨B,E,K x,q x,ho x,hb x⟩ :=
    funext fun x => he _ (hp x)
  rwa [← eq]

theorem value [Fintype I] {A : Type} [Fintype A] [DecidableEq A]
    (P : GainMap I → Prop) (Y : I → CMatrix A) : Test P (fun S => S.value Y) := by
  constructor
  intro U _ _ _ _ B E _ _ _ _ K q ho hb hk hq hp
  exact BoundedTest.of_continuous (Joint.fixed (joint_coefficients K q ho hb hk hq) Y)

end Test

def Parameters {U : Type} [MeasurableSpace U] (P : GainMap I → Prop) (S : U → GainMap I) :=
  ∀ {f}, Test P f → BoundedTest (fun x => f (S x))

theorem parameter_coefficients {U : Type} [TopologicalSpace U] [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U]
    {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (K : U → I → Matrix B E ℂ) (q : U → I → ℝ)
    (ho : ∀ x, OrthogonalMap (K x) (q x)) (hb : ∀ x i, q x i ≤ 1)
    (hk : Continuous K) (hq : Continuous q) (hp : ∀ x, P ⟨B,E,K x,q x,ho x,hb x⟩) :
    Parameters P (fun x => ⟨B,E,K x,q x,ho x,hb x⟩) :=
  fun {_} hf => hf.check K q ho hb hk hq hp

end StrongAdditivity.IntegralProbe
