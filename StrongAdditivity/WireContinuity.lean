import StrongAdditivity.WireAction

/-! # The relative logarithm preserves rapid equivalence on endomorphisms -/

noncomputable section
namespace StrongAdditivity.Wire
open Matrix QIT Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X : SeqMat A}

theorem tiny_log (P : Wire s X X) (hx : s.Moderate fun j => HS (X j))
    (he : s.Tiny (P.L * X)) :
    s.Tiny (fun j => logDiff (X j) (P.L j * X j)) := by
  let r := fun j => 1 + ‖P.L j‖ + ‖P.R j‖
  have hr : s.Moderate r := ((DecayScale.Moderate.const s 1).add P.left).add P.right
  have hm : s.Moderate (fun j => hsSq (X j)) := by simpa only [HS_sq] using hx.pow 2
  have hc := (DecayScale.Moderate.const s 1).add
    (((DecayScale.Moderate.const s 2).mul (hr.pow 2)).mul hm)
  have hd := (DecayScale.Moderate.const s 4).mul_fast he
  apply DecayScale.Fast.of_sq
  apply (hd.mul_mod hc).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (sq_nonneg _),HS_sq]
  have hh := P.relative j (r := r j) (by unfold r; linarith [norm_nonneg (P.R j)])
    (by unfold r; linarith [norm_nonneg (P.L j)])
  have hp : 0 < r j := by unfold r; positivity
  rcases (HS_nonneg (P.L j * X j)).eq_or_lt with h|h
  · have hz := (HS_zero_iff _).mp h.symm
    simp [Pi.mul_apply,hz,logDiff,hsSq]
  · exact logDiff_small hh (pow_pos hp _) h le_rfl

theorem Same.log {P Q : Wire s X X} (h : P.Same Q)
    (hx : s.Moderate fun j => HS (X j)) :
    s.Near (fun j => logDiff (X j) (P.L j * X j))
      (fun j => logDiff (X j) (Q.L j * X j)) := by
  have he : s.Tiny ((P.sub Q).L * X) := by
    change s.Tiny ((P.L-Q.L)*X)
    rw [sub_mul]
    exact h
  have hl := (P.sub Q).tiny_log hx he
  simp only [sub,Pi.sub_apply,Matrix.sub_mul,logDiff_sub] at hl
  exact hl

end StrongAdditivity.Wire
