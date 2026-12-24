import StrongAdditivity.Peeling

/-! # Convex combinations at a fixed number of copies -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace MarginalCost
open Filter Topology
variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {p : ℝ}

def weights (h : 0 ≤ p) (h' : p ≤ 1) : Law Bool :=
  ⟨(fun b => if b then p else 1 - p), by
    constructor
    · intro i
      cases i <;> simp [h,h']
    · simp⟩

theorem mix_two (h : 0 ≤ p) (h' : p ≤ 1) (ρ σ : State A) :
    ((weights h h').mix (fun b => if b then σ else ρ)).matrix =
      (1-p) • ρ.matrix + p • σ.matrix := by
  rw [Law.mix_matrix,Fintype.sum_bool,add_comm]
  rfl

theorem binary_matrix (h : 0 ≤ p) (h' : p ≤ 1) (ρ σ : State A) :
    (State.binaryMix p ρ σ h h').matrix = (1-p) • ρ.matrix + p • σ.matrix := by
  rw [State.binaryMix_matrix]
  change (↑(Real.toNNReal (1-p)) : ℝ) • ρ.matrix + (↑(Real.toNNReal p) : ℝ) • σ.matrix = _
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr h'),Real.coe_toNNReal _ h]

theorem mix_tail (h : 0 ≤ p) (h' : p ≤ 1) (ρ σ : State (A × B)) (τ : State (C × D)) :
    EF (pairProd (State.binaryMix p ρ σ h h') τ) ≤
      (1-p)*EF (pairProd ρ τ) + p*EF (pairProd σ τ) := by
  rw [show State.binaryMix p ρ σ h h' = _ from State.ext
    ((binary_matrix h h' ρ σ).trans (mix_two h h' ρ σ).symm), pairProd_mix_left]
  apply (EF_convex _ _).trans_eq
  rw [Fintype.sum_bool,add_comm]
  rfl

/-- A uniform affine bound follows from convergence of the average cost. -/
theorem affine (ρ : State (A × B)) {a : ℝ} (ha : EC ρ < a) :
    ∃ b : ℝ, ∀ n : ℕ, blockEF ρ n ≤ n*a + b := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((EC_limit ρ).eventually (gt_mem_nhds ha)).and (eventually_gt_atTop 0))
  let b := ∑ j ∈ Finset.range N, |blockEF ρ j - j*a|
  refine ⟨b, fun n => ?_⟩
  rcases le_or_gt N n with h|h
  · have hp : 0 < (n:ℝ) := by exact_mod_cast (hN n h).2
    have hq : blockEF ρ n / n < a := (hN n h).1
    have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith [(div_lt_iff₀ hp).mp hq]
  · have hu : |blockEF ρ n - n*a| ≤ b :=
      Finset.single_le_sum (f := fun j : ℕ => |blockEF ρ j - j*a|)
        (fun j _ => abs_nonneg _) (Finset.mem_range.mpr h)
    linarith [(le_abs_self _).trans hu]

end MarginalCost

end StrongAdditivity
