import StrongAdditivity.CouplingChoi
import StrongAdditivity.CostNoise
import Mathlib.Tactic.Module

/-! # A completely positive perturbation with quadratic noise -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace MarginalCost
open scoped ComplexOrder MatrixOrder Kronecker
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable {t c : ℝ}

def pureMap (K : CMatrix A) := MatrixMap.ofKraus (fun _ : Unit => K)

theorem pure_apply (K X : CMatrix A) : pureMap K X = K*X*Kᴴ := by
  simp [pureMap,MatrixMap.ofKraus]

theorem pure_choi (K : CMatrix A) :
    (pureMap K).choi = rankOneMatrix (column K) := by
  rw [pureMap,MatrixMap.choi_ofKraus,Fintype.sum_unique]
  rfl

theorem replace_choi (ρ : State A) :
    (Channel.replacer (a := A) ρ).map.choi = (1:CMatrix A) ⊗ₖ ρ.matrix := by
  ext i j
  simp only [MatrixMap.choi,Channel.replacer_map,trace_single_one,Matrix.smul_apply,
    smul_eq_mul,kroneckerMap_apply,Matrix.one_apply]

def remainderMap (ρ : State A) (K : CMatrix A) (c : ℝ) : MatrixMap A A :=
  (2*c) • (Channel.replacer ρ).map - pureMap K

theorem supported_cp (ρ : State A) {K : CMatrix A} (hk : ∃ L, K = ρ.matrix * L) :
    ∃ c : ℝ, 0 < c ∧ (remainderMap ρ K c).IsCompletelyPositive := by
  obtain ⟨L,rfl⟩ := hk
  obtain ⟨c,hc,hl⟩ := column_bound ρ L
  refine ⟨c,hc,?_⟩
  change ((2*c) • (Channel.replacer (a := A) ρ).map.choi -
    (pureMap (ρ.matrix*L)).choi).PosSemidef
  rw [replace_choi,pure_choi]
  exact nonneg_iff_posSemidef.mp (sub_nonneg.mpr hl)

/-- This map need only be trace preserving after averaging over one input. -/
def perturb (ρ : State A) (K : CMatrix A) (c t : ℝ) : MatrixMap A A :=
  (1/2-c*t^2) • (Channel.idChannel A).map + (1/2:ℝ) • pureMap (1-t • K) +
    (t^2/2) • remainderMap ρ K c

theorem perturb_cp (ρ : State A) {K : CMatrix A} (hr : (remainderMap ρ K c).IsCompletelyPositive)
    (hp : c*t^2 ≤ 1/2) : (perturb ρ K c t).IsCompletelyPositive :=
  Matrix.PosSemidef.add
    (Matrix.PosSemidef.add
      (Matrix.PosSemidef.smul (Channel.idChannel A).completelyPositive (sub_nonneg.mpr hp))
      (Matrix.PosSemidef.smul (MatrixMap.ofKraus_completelyPositive
        (fun _ : Unit => 1-t • K)) (by norm_num : (0:ℝ) ≤ 1/2)))
    (Matrix.PosSemidef.smul hr (by positivity : 0 ≤ t^2/2))

theorem perturb_apply (ρ : State A) (K X : CMatrix A) (c t : ℝ) :
    perturb ρ K c t X =
      (1-c*t^2) • X + (c*t^2) • (X.trace • ρ.matrix) - (t/2) • (K*X+X*Kᴴ) := by
  simp only [perturb,remainderMap,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
    Channel.idChannel_map_eq_linearMap_id,LinearMap.id_apply,pure_apply,Channel.replacer_map,
    conjTranspose_sub,conjTranspose_one,conjTranspose_smul,star_trivial,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul]
  module

end MarginalCost

end StrongAdditivity
