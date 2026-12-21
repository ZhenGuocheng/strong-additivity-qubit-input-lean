import StrongAdditivity.PeakTail
import StrongAdditivity.Uniform

/-! # Homogeneity and size-independent bounds of the regulated score -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
theorem G_real_scale (X : Matrix D F ℂ) (r : ℝ) :
    G (r • X) = phi (r^2) * hsSq X + r^2 * G X := by
  rw [G, Matrix.conjTranspose_smul,star_trivial, Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← sq,g_scale (posSemidef_self_mul_conjTranspose _).isHermitian]
  rfl

omit [DecidableEq D] [DecidableEq F] [DecidableEq I] in
theorem tupleMass_scale (Y : I → Matrix D F ℂ) (r : ℝ) :
    tupleMass (r • Y) = r^2 * tupleMass Y := by
  simp only [tupleMass_eq,Pi.smul_apply,HS_smul,mul_pow,sq_abs,Finset.mul_sum]

omit [DecidableEq I] [DecidableEq D] [DecidableEq F] in
theorem tupleMass_zero {Y : I → Matrix D F ℂ} (h : tupleMass Y = 0) : Y = 0 := by
  funext i
  have he := (hsSq_le_mass Y i).trans_eq h
  rw [← HS_sq] at he
  exact (HS_zero_iff _).mp (by nlinarith)

omit [DecidableEq I] [DecidableEq D] [DecidableEq F] in
theorem cost_scale {C : CMatrix I} (hc : C.IsHermitian) (Y : I → Matrix D F ℂ) (r : ℝ) :
    (blockCost C (r • Y)).re = r^2 * (blockCost C Y).re := by
  change costPair C _ _ = r^2 * costPair C Y Y
  rw [costPair_smul,costPair_symm hc _ Y,costPair_smul,sq,mul_assoc]

omit [DecidableEq E] [DecidableEq F] in
theorem J₀_scale {K : I → Matrix B E ℂ} (hk : OrthogonalMap K (fun _ => 1))
    {C : CMatrix I} (hc : C.IsHermitian) (Y : I → Matrix D F ℂ) (r : ℝ) :
    J₀ K C (r • Y) = r^2 * J₀ K C Y := by
  rw [J₀,J₀,combine_smul,G_real_scale,cost_scale hc,← HS_sq,hk.HS_sq_combine]
  simp only [Pi.smul_apply,G_real_scale,Finset.sum_add_distrib,one_mul,← HS_sq,← Finset.mul_sum]
  ring

theorem linkPenalty_scale {X Z : CMatrix D} (hx : X.IsHermitian) (hz : Z.IsHermitian)
    (p q : ℝ) (N : ℕ) (r : ℝ) :
    linkPenalty p q N (r • X) (r • Z) = r * linkPenalty p q N X Z := by
  rw [linkPenalty, linkPenalty,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm (p^k) r Z, smul_comm (p^k) r X,
    mixGain_scale hx (hz.smul (show IsSelfAdjoint (p^k) from rfl)),
    mixGain_scale hz (hx.smul (show IsSelfAdjoint (p^k) from rfl))]
  ring

namespace Regulation
variable (u : Regulation I)

omit [DecidableEq I] [DecidableEq F] in
theorem side_scale (m : Matching I) (N : ℕ) (Y : I → Matrix D F ℂ) (r : ℝ) :
    u.side m N (r • Y) = r^2 * u.side m N Y := by
  unfold side Matching.sumPairs Matching.total
  rw [← mul_div_assoc,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply,Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,← sq]
  exact linkPenalty_scale (posSemidef_self_mul_conjTranspose _).isHermitian
    (posSemidef_self_mul_conjTranspose _).isHermitian _ _ _ _

omit [DecidableEq I] in
theorem penalty_scale (N : ℕ) (Y : I → Matrix D F ℂ) (r : ℝ) :
    u.penalty N (r • Y) = r^2 * u.penalty N Y := by
  have h : adjBlocks (r • Y) = r • adjBlocks Y := by
    funext i
    simp [adjBlocks]
  rw [penalty,penalty,h,side_scale,side_scale,mul_add]

omit [DecidableEq E] in
theorem score_scale {K : I → Matrix B E ℂ} (hk : OrthogonalMap K (fun _ => 1))
    {C : CMatrix I} (hc : C.IsHermitian) (N : ℕ) (Y : I → Matrix D F ℂ) (r : ℝ) :
    u.score K C N (r • Y) = r^2 * u.score K C N Y := by
  rw [score, score,J₀_scale hk hc,penalty_scale]
  ring

theorem unit_bound {K : I → Matrix B E ℂ} (hk : OrthogonalMap K (fun _ => 1)) (C : CMatrix I) :
    ∃ R : ℝ, ∀ (A : Type) [Fintype A] [DecidableEq A] (Y : I → CMatrix A),
      tupleMass Y = 1 → ∀ N, u.score K C N Y ≤ R := by
  obtain ⟨L,_,h⟩ := cost_bound C
  have hh : ∀ i j, hsInner (K i) (K j) = (1 : CMatrix I) i j := by
    intro i j
    simp only [hk i j, Matrix.one_apply,Complex.ofReal_one]
  let V := isometryOfFrame K hh
  refine ⟨Real.log (Fintype.card I) + Real.log (Fintype.card B) + L + u.ε * (2*u.penaltyFactor),?_⟩
  intro A _ _ Y hy N
  have h₁ := blockObjective_bounded V h (pack Y hy)
  rw [← J₀_eq,blocks_pack] at h₁
  have h₂ := (u.penalty_bounds N Y).2
  rw [hy,mul_one] at h₂
  exact add_le_add (le_trans (le_abs_self _) h₁) (mul_le_mul_of_nonneg_left h₂ u.pos.le)

end Regulation
end StrongAdditivity
