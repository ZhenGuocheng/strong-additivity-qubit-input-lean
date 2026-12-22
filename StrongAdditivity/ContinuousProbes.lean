import StrongAdditivity.ProbeTrial

/-! # Joint continuity of the gain and finite-difference kernels -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {U : Type} [TopologicalSpace U] {I A : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] {S : U → GainMap I}

def Joint (S : U → GainMap I) : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D],
    Continuous fun p : U × (I → CMatrix D) => (S p.1).value p.2

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

theorem joint_coefficients (K : U → I → Matrix B E ℂ) (q : U → I → ℝ)
    (ho : ∀ x, OrthogonalMap (K x) (q x)) (hb : ∀ x i, q x i ≤ 1)
    (hk : Continuous K) (hq : Continuous q) :
    Joint (fun x => ⟨B,E,K x,q x,ho x,hb x⟩) := by
  intro D _ _
  have hc : Continuous fun p : U × (I → CMatrix D) => combine (K p.1) p.2 := by
    unfold combine
    refine continuous_finsetSum _ fun i _ => continuous_matrix fun j k => ?_
    exact (((continuous_apply i).comp (hk.comp continuous_fst)).matrix_elem _ _).mul
      (((continuous_apply i).comp continuous_snd).matrix_elem _ _)
  exact (continuous_G.comp hc).sub (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (hq.comp continuous_fst)).mul
      (continuous_G.comp ((continuous_apply i).comp continuous_snd)))

theorem Joint.adj (h : Joint S) : Joint (fun u => (S u).adj) := by
  intro D _ _
  have hx : Continuous (adjBlocks (I := I) (D := D) (F := D)) :=
    continuous_pi fun i => (continuous_apply i).matrix_conjTranspose
  simp only [GainMap.value_adj]
  exact (h (D := D)).comp (continuous_fst.prodMk (hx.comp continuous_snd))

theorem Joint.fixed (h : Joint S) (Y : I → CMatrix A) :
    Continuous fun x => (S x).value Y :=
  (h (D := A)).comp (continuous_id.prodMk continuous_const)

theorem Joint.flux (h : Joint S) (T : Trial I A) :
    Continuous fun p : U × ℝ => (S p.1).flux T.Y T.D T.h p.2 := by
  apply Continuous.div_const
  exact ((h (D := A ⊕ A)).comp (continuous_fst.prodMk ((continuous_trialTuple T.Y T.D T.h).comp
    continuous_snd))).sub ((continuous_const.add (Real.continuous_exp.comp continuous_snd)).mul
      ((Joint.fixed h T.Y).comp continuous_fst))

end StrongAdditivity.IntegralProbe
