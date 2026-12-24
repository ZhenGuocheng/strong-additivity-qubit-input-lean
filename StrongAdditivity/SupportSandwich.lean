import StrongAdditivity.ReferenceGrams
import StrongAdditivity.RelativeOrder

/-! # Operator sandwich and logarithmic comparison on the coefficient range -/

noncomputable section
namespace StrongAdditivity.RelativeLog
open QIT Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {I B E A : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
    {K : I → Matrix B E ℂ} {N Y Z : I → CMatrix A} {M : B → CMatrix A} {x a : ℝ}
open IntegralProbe
variable [Nonempty I] {m : Matching I} {d : ℝ}


def upper (I : Type) [Fintype I] : ℝ := 4 * (Fintype.card I : ℝ)^2

theorem upper_one (I : Type) [Fintype I] [Nonempty I] : 1 ≤ upper I := by
  have hn : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  unfold upper
  nlinarith

variable {s : ℝ} {L : B → CMatrix A}

/- The normalization factor is one for the flag and the signed component, two for
the original probes. The inequalities hold on the entire ambient space. -/
omit [DecidableEq E] in
theorem sandwich (hg : GramControl K a) (ha : 0 < a) (ha' : a ≤ 1)
    (hy : ∀ i, (rowG Y i).PosDef) (hx : 0 < x) (hx' : x ≤ 1)
    (hc : ∀ i, x • rowG Y (m.mate i) ≤ rowG Y i)
    (hl : Respects K (reference m Y) L) (hd : ∀ b, (L b).PosDef)
    (hk : ∀ i, hsSq (K i) ≤ 1) (hf : d • activePart (total K) ≤ total K)
    (hs : 1 ≤ s) (hs' : s ≤ 2) :
    ((ratio I a (2/x))⁻¹*d) • restricted K L ≤ (s • combine K Y) * (s • combine K Y)ᴴ ∧
      (s • combine K Y) * (s • combine K Y)ᴴ ≤ upper I • restricted K L := by
  have hu : 1 ≤ 2/x := (le_div_iff₀ hx).mpr (by linarith)
  have hp := zero_lt_one.trans_le (ratio_large (I := I) ha ha' hu)
  obtain ⟨h₁,h₂⟩ := reference_bounds hl hd hy hk hf
  have h₃ := output_lower hg ha ha' hu (reference_positive hy) (reference_upper hx hx' hc)
  have h₄ := output_upper K (Y := Y) (N := reference m Y) (fun i => reference_lower i)
  have h₅ := (posSemidef_self_mul_conjTranspose (combine K Y)).nonneg
  rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  constructor
  · rw [← smul_smul]
    refine (smul_le_smul_of_nonneg_left h₁ (inv_pos.mpr hp).le).trans (h₃.trans ?_)
    exact (one_smul ℝ _).symm.trans_le (smul_le_smul_of_nonneg_right
      (one_le_mul_of_one_le_of_one_le hs hs) h₅)
  apply (smul_le_smul_of_nonneg_right (show s*s ≤ 4 by nlinarith) h₅).trans
  rw [upper,sq,← smul_smul,← smul_smul]
  exact smul_le_smul_of_nonneg_left
    (h₄.trans (smul_le_smul_of_nonneg_left h₂ (Nat.cast_nonneg _))) (by norm_num)

/-- Operator monotonicity on a positive definite comparison interval. -/
theorem op_compare {X H : CMatrix A} {u v : ℝ} (hx : X.PosDef)
    (hu : 0 < u) (hu' : u ≤ 1) (hv : 1 ≤ v) (hl : u • X ≤ H) (hh : H ≤ v • X) :
    ‖cfc Real.log H - cfc Real.log X‖ ≤ Real.log v - Real.log u := by
  have h₁ := log_order (hx.smul hu) hl
  have h₂ := log_order ((hx.smul hu).isStrictlyPositive.of_le hl).posDef hh
  rw [log_scale hx hu] at h₁
  rw [log_scale hx (zero_lt_one.trans_le hv)] at h₂
  have hn := Real.log_nonpos hu.le hu'
  have hp := Real.log_nonneg hv
  apply RelativeOrder.norm
  refine ⟨by linarith,?_,?_⟩
  · exact (smul_le_smul_of_nonneg_right (by linarith : -(Real.log v - Real.log u) ≤
      Real.log u) zero_le_one).trans (le_sub_iff_add_le.mpr h₁)
  exact (sub_le_iff_le_add.mpr h₂).trans (smul_le_smul_of_nonneg_right
    (by linarith : Real.log v ≤ Real.log v - Real.log u) zero_le_one)

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem edge_log_exact (hy : ∀ i, (rowG Y i).PosDef) (hx : 0 < x)
    (hc : ∀ i, x • rowG Y (m.mate i) ≤ rowG Y i) (i : I) :
    ‖cfc Real.log (reference m Y i) - logLeft (Y i)‖ ≤ Real.log (1+x⁻¹) := by
  obtain ⟨h,h'⟩ := edge_compare hx hc i
  have hh : 1 ≤ 1+x⁻¹ := le_add_of_nonneg_right (by positivity)
  have hu := smul_le_smul_of_nonneg_left h (zero_le_one.trans hh)
  rw [smul_inv_smul₀ (zero_lt_one.trans_le hh).ne'] at hu
  simpa only [Real.log_one,sub_zero,rowG,logLeft] using op_compare (hy i) zero_lt_one le_rfl hh
    (by rw [one_smul]; exact h') hu

/-- On the null space we complete the output with the reference itself, so the
difference of logarithms there is zero. -/
theorem supported_norm {X R P : CMatrix A} {u v : ℝ}
    (hp : P.PosSemidef) (hr : R.PosDef) (hc : Commute P R)
    (hu : 0 < u) (hu' : u ≤ 1) (hv : 1 ≤ v)
    (hl : u • ((1-P) * R) ≤ X) (hh : X ≤ v • ((1-P)*R)) :
    ‖cfc Real.log (X + P*R) - cfc Real.log R‖ ≤ Real.log v - Real.log u := by
  have hn := hc.mul_nonneg hp.nonneg hr.posSemidef.nonneg
  have h : (1-P) * R + P * R = R := by rw [← Matrix.add_mul,sub_add_cancel,Matrix.one_mul]
  apply op_compare hr hu hu' hv
  · have h₁ := add_le_add hl ((smul_le_smul_of_nonneg_right hu' hn).trans_eq (one_smul ℝ _))
    rwa [← smul_add,h] at h₁
  have h₂ := add_le_add hh ((one_smul ℝ _).symm.trans_le (smul_le_smul_of_nonneg_right hv hn))
  rwa [← smul_add,h] at h₂

omit [DecidableEq I] [Nonempty I] [DecidableEq E] in
theorem support_log {u v : ℝ}
    (hy : ∀ i, (rowG Y i).PosDef)
    (hl : Respects K (reference m Y) L) (hd : ∀ b, (L b).PosDef)
    (hu : 0 < u) (hu' : u ≤ 1) (hv : 1 ≤ v)
    (h₁ : u • restricted K L ≤ (s • combine K Y) * (s • combine K Y)ᴴ)
    (h₂ : (s • combine K Y) * (s • combine K Y)ᴴ ≤ v • restricted K L) (Z : I → CMatrix A) :
    HS (logLeft (s • combine K Y) * combine K Z -
        combine K (act (fun i => cfc Real.log (reference m Y i)) Z)) ≤
        (Real.log v - Real.log u) * HS (combine K Z) := by
  let F := total K
  let P := patch F
  let J := (1 : CMatrix A)
  have hf : F.PosSemidef := nonneg_iff_posSemidef.mp (total_nonneg K)
  have hj : J.PosDef := Matrix.PosDef.one
  have hp : P.PosSemidef := nonneg_iff_posSemidef.mp (patch_nonneg hf)
  have hi : (P ⊗ₖ J) * (P ⊗ₖ J) = P ⊗ₖ J := by
    rw [← Matrix.mul_kronecker_mul,show P * P = P from (patch_eq hf).1,
      show J * J = J from Matrix.one_mul _]
  have hsum : activePart F ⊗ₖ J + P ⊗ₖ J = 1 := by
    change (1 - P) ⊗ₖ (1:CMatrix A) + _ = _
    rw [← Matrix.add_kronecker,sub_add_cancel,Matrix.one_kronecker_one]
  have heq := eq_sub_of_add_eq hsum
  obtain ⟨ht',_⟩ := range_commute hf (respects_commute hl (reference_positive hy) hd)
  have hz : (P ⊗ₖ J) * ((s • combine K Y) * (s • combine K Y)ᴴ) = 0 := by
    rw [← Matrix.mul_assoc,Matrix.mul_smul,show (P ⊗ₖ J)*combine K Y = 0 from patch_kills K Y,
      smul_zero,Matrix.zero_mul]
  unfold restricted at h₁ h₂
  rw [heq] at h₁ h₂
  have hnorm := supported_norm (hp.kronecker hj.posSemidef) (labels_definite hd) ht' hu hu' hv h₁ h₂
  have h := (HS_mul_left _ (combine K Z)).trans
    (mul_le_mul_of_nonneg_right hnorm (HS_nonneg _))
  have he : Respects K (fun i => cfc Real.log (reference m Y i)) (fun b => cfc Real.log (L b)) :=
    fun i b e h₀ => congrArg (cfc Real.log) (hl i b e h₀)
  rw [Matrix.sub_mul,supported_log (posSemidef_self_mul_conjTranspose _).isHermitian
    (hp.kronecker hj.posSemidef).isHermitian hi hz (labels_definite hd).isHermitian ht' (patch_kills K Z),
    on_labels (fun b => (hd b).isHermitian),← he.combine_act] at h
  exact h

end StrongAdditivity.RelativeLog
