import StrongAdditivity.AreaUpper
import StrongAdditivity.ActionCost

/-! # A common finite-difference test for all components of the integral objective -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

/-- An integral or a finite weighted sum of scalar functions of a block map. -/
abbrev Average (I : Type) [DecidableEq I] := (GainMap I → ℝ) → ℝ

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

structure Trial (I A : Type) where
  Y : I → CMatrix A
  D : I → CMatrix A
  Z : I → CMatrix A
  h : ℝ
  k : ℝ
  R : ℝ
  slack : ℝ

variable (F : Average I)

def mass := F fun _ => 1

def value (Y : I → CMatrix A) := F fun S => S.value Y

namespace Trial
variable (T : Trial I A)

def flux (t : ℝ) := (value F (trialTuple T.Y T.D (copyScale t) T.h) -
    (1 + Real.exp t) * value F T.Y) / T.h^2

def test (S : GainMap I) :=
  T.slack + 2 * S.area T.Y T.D T.h T.R +
    (S.value (stepBlocks T.Y T.Z T.k) - S.value T.Y) / T.k

def result :=
  T.slack * mass F + 2 * (∫ t in (-T.R)..T.R, T.flux F t) +
    (value F (stepBlocks T.Y T.Z T.k) - value F T.Y) / T.k

end Trial

/-- The test can be integrated by evaluating its individual finite differences. -/
def Exact : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] (T : Trial I D), 0 ≤ T.R →
    IntervalIntegrable (T.flux F) volume (-T.R) T.R ∧ F T.test = T.result F

namespace Exact
variable {F} {H : Average I}

theorem point (S : GainMap I) : Exact (fun f => f S) := by
  intro D _ _ T _
  exact ⟨(S.continuous_flux T.Y T.D T.h).intervalIntegrable _ _,
    by simp only [Trial.test,Trial.result,mass,value,Trial.flux,GainMap.area,GainMap.flux,mul_one]⟩

theorem add (hf : Exact F) (hg : Exact H) : Exact (fun f => F f + H f) := by
  intro D _ _ T hr
  obtain ⟨hx,hy⟩ := hf T hr
  obtain ⟨hx',hy'⟩ := hg T hr
  have he : T.flux (fun f => F f + H f) = fun t => T.flux F t + T.flux H t := by
    funext t
    simp only [Trial.flux,value]
    ring
  rw [he]
  refine ⟨hx.add hx',?_⟩
  simp only [Trial.result,he,intervalIntegral.integral_add hx hx',hy,hy',mass,value]
  ring

theorem smul (hf : Exact F) (b : ℝ) : Exact (fun f => b * F f) := by
  intro D _ _ T hr
  obtain ⟨hx,hy⟩ := hf T hr
  have he : T.flux (fun f => b * F f) = fun t => b * T.flux F t := by
    funext t
    simp only [Trial.flux,value]
    ring
  rw [he]
  refine ⟨hx.const_mul b,?_⟩
  simp only [Trial.result,he,intervalIntegral.integral_const_mul,hy,mass,value]
  ring

theorem sum {L : Type} (s : Finset L) (P : L → Average I) (hp : ∀ i, Exact (P i)) :
    Exact (fun f => ∑ i ∈ s, P i f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro D _ _ T _
    constructor
    · have he : T.flux (fun f => ∑ i ∈ (∅ : Finset L), P i f) = fun _ => 0 := by
        funext t
        simp [Trial.flux,value]
      rw [he]
      exact intervalIntegrable_const
    · simp [Trial.flux,Trial.result,mass,value]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact Exact.add (F := P i) (H := fun f => ∑ j ∈ s, P j f) (hp i) ih

end Exact

end StrongAdditivity.IntegralProbe
