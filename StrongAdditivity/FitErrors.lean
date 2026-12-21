import StrongAdditivity.FitDirection

/-! # Changing the direction inside a logarithmic difference -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  {u : Regulation I} {Y N W D T Z : I → CMatrix A} {a r c : ℝ} {S : GainMap I}

omit [DecidableEq A] [DecidableEq I] in
theorem mass_sub_symm (D T : I → CMatrix A) : tupleMass (D-T) = tupleMass (T-D) := by
  rw [tupleMass_eq,tupleMass_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply,Pi.sub_apply,show D i-T i = -(T i-D i) by abel]
  rw [HS_sq,HS_sq,hsSq,hsSq,Matrix.conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]

namespace GainMap

theorem leftLog_sub (S : GainMap I) (Y D T : I → CMatrix A) :
    S.leftLog Y (D-T) = S.leftLog Y D - S.leftLog Y T := by
  have he : (fun i => logLeft (Y i) * (D-T) i) =
      (fun i => logLeft (Y i) * D i) - (fun i => logLeft (Y i) * T i) :=
    funext fun _ => Matrix.mul_sub _ _ _
  rw [leftLog,leftLog,leftLog,he,combine_sub,combine_sub,Matrix.mul_sub]
  abel

namespace Fit
variable (h : S.Fit Y D T Z c) {t : ℝ}
include h

omit [DecidableEq A] in
theorem distD : √(tupleMass (Z-D)) ≤ √(tupleMass (D-T)) := by
  rcases h.choice with rfl|rfl
  · simp
  · rw [mass_sub_symm]

omit [DecidableEq A] in
theorem distT : √(tupleMass (Z-T)) ≤ √(tupleMass (D-T)) := by
  rcases h.choice with rfl|rfl
  · exact le_rfl
  · simp

theorem left_change [Nonempty I] [Nonempty A] (hc : 0 ≤ c) (ht : 0 < t) (ht' : t ≤ 1)
    (he : √(tupleMass (D-T)) ≤ t) :
    HS (S.leftLog Y Z - S.leftLog Y T) ≤
      centerFactor I (Fintype.card S.B) (tupleMass Y) (4*c) * √t := by
  rw [← leftLog_sub]
  apply left_small (by positivity) _ _ ht ht' (h.distT.trans he)
  · exact fun i => ((h.selected.block i).sub (h.t i)).left
  · rw [combine_sub]
    exact left_gram_sub h.selected.combined.left h.left

theorem right_change [Nonempty I] [Nonempty A] (hc : 0 ≤ c) (ht : 0 < t) (ht' : t ≤ 1)
    (he : √(tupleMass (D-T)) ≤ t) :
    HS (S.rightLog Y Z - S.rightLog Y D) ≤
      centerFactor I (Fintype.card S.E) (tupleMass Y) (4*c) * √t := by
  have ha := h.distD.trans he
  rw [← HS_adj,conjTranspose_sub,← S.adj_leftLog,← S.adj_leftLog]
  change HS (S.adj.leftLog (adjBlocks Y) (adjBlocks Z) - S.adj.leftLog (adjBlocks Y) (adjBlocks D)) ≤
    centerFactor I (Fintype.card S.adj.B) (tupleMass Y) (4*c) * √t
  rw [← leftLog_sub]
  have he' : adjBlocks Z - adjBlocks D = adjBlocks (Z-D) := by
    funext i
    simp [adjBlocks]
  rw [he',← tupleMass_adj Y]
  rw [← tupleMass_adj (Z-D)] at ha
  apply left_small (by positivity) _ _ ht ht' ha
  · exact fun i => ((h.selected.block i).sub (h.d i)).adj.left
  · change combine (adjBlocks S.K) (adjBlocks (Z-D)) *
        (combine (adjBlocks S.K) (adjBlocks (Z-D)))ᴴ ≤
      (4*c) • (combine (adjBlocks S.K) (adjBlocks Y) * (combine (adjBlocks S.K) (adjBlocks Y))ᴴ)
    rw [combine_adj,combine_adj,combine_sub,conjTranspose_sub]
    apply left_gram_sub
    · exact h.selected.combined.adj.left
    · rw [conjTranspose_conjTranspose,conjTranspose_conjTranspose]
      exact h.right

end Fit
end GainMap
end StrongAdditivity
