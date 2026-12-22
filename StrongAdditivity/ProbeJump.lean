import StrongAdditivity.ProbeSum

/-! # Isolating one component of the nonnegative sum -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix Filter Topology

variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {u : Regulation I} {K : I → Matrix B E ℂ}
    {C : CMatrix I} {w : u.Samples K C} {a : ℝ}

omit [DecidableEq I] [DecidableEq E] in
theorem Cut.large (d : w.Cut) (k : ℕ) : ∀ᶠ j in atTop, k < d.k j := by
  filter_upwards [d.fast_rate.tendsto.eventually (gt_mem_nhds (pow_pos u.q_pos k))] with j hj
  by_contra! he
  exact not_lt.mpr (pow_le_pow_of_le_one u.q_pos.le u.decay.le he) hj

omit [DecidableEq E] in
theorem Cut.eventually_mem (d : w.Cut) (l : Label I) : ∀ᶠ j in atTop, l ∈ labels I (d.k j) := by
  rcases l with _|⟨b,k,i⟩
  · exact Eventually.of_forall fun _ => by simp [labels]
  · exact (d.large k).mono fun _ hj => (mem_labels _ _).mpr hj

namespace Probe
variable [Nonempty I] (v : w.Probe) (h : CycleData u K C a) (hu : u.Separated) (ho : w.Optimal)
include hu ho

theorem fast_jump (l : Label I) :
    w.scale.Fast (fun j => HS ((u.component h.regular.orthogonal l).jump (w j).Y
      (v.D j) (v.T j))) := by
  obtain ⟨d,hd⟩ := v.adaptive
  have hw := u.weight_pos l
  apply DecayScale.Fast.of_sq
  apply ((DecayScale.Moderate.const w.scale (u.coeffWeight l)⁻¹).mul_fast
    (v.fast_sum h hu ho d hd)).of_bound
  filter_upwards [d.eventually_mem l] with j hj
  rw [abs_of_nonneg (sq_nonneg _),HS_sq,← div_eq_inv_mul,le_div_iff₀' hw]
  exact u.subterm_le h.regular.orthogonal (d.k j)
    (fun S => hsSq (S.jump (w j).Y (v.D j) (v.T j))) l hj (fun _ _ => hsSq_nonneg _)

include h in
theorem row_jump (i : I) :
    w.scale.Fast (fun j => HS ((u.sideMap u.row 0 i).jump (w j).Y (v.D j) (v.T j))) :=
  v.fast_jump h hu ho (some (true,0,i))

include h in
theorem col_jump (i : I) :
    w.scale.Fast (fun j => HS ((u.sideMap u.col 0 i).adj.jump (w j).Y (v.D j) (v.T j))) :=
  v.fast_jump h hu ho (some (false,0,i))

end Probe
end StrongAdditivity.Regulation.Samples
