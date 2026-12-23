import StrongAdditivity.GramSandwichLabels
import StrongAdditivity.EdgeReference

/-! # Logarithms of combined blocks using a common positive reference -/

noncomputable section
namespace StrongAdditivity.RelativeLog
open QIT Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {I B E A : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
    {K : I → Matrix B E ℂ} {N Y Z : I → CMatrix A} {M : B → CMatrix A} {x a : ℝ}
variable [Nonempty I] {m : Matching I}

omit [DecidableEq E] in
theorem weighted_log (hg : GramControl K a) (ha : 0 < a) (ha' : a ≤ 1)
    (hy : ∀ i, (rowG Y i).PosDef) (hx : 0 < x) (hx' : x ≤ 1)
    (hc : ∀ i, x • rowG Y (m.mate i) ≤ rowG Y i)
    (hr : RowSupport m K) (Z : I → CMatrix A) :
    HS (logLeft (combine K Y) * combine K Z -
      ((cfc Real.log (total K + patch (total K)) ⊗ₖ (1:CMatrix A)) * combine K Z +
        combine K (act (fun i => cfc Real.log (reference m Y i)) Z))) ≤
        (Real.log (Fintype.card I) - Real.log (ratio I a (2/x))⁻¹) * HS (combine K Z) := by
  obtain ⟨L,hl,hd⟩ := reference_lift hr hy
  let F := total K
  let P := patch F
  let J := (1 : CMatrix A)
  let D := labelOp L
  have hf : F.PosSemidef := nonneg_iff_posSemidef.mp (total_nonneg K)
  have hj : J.PosDef := Matrix.PosDef.one
  have hp : P.PosSemidef := nonneg_iff_posSemidef.mp (patch_nonneg hf)
  have hu : (F ⊗ₖ J + P ⊗ₖ J).PosDef := by
    rw [← Matrix.add_kronecker]
    exact (patch_definite hf).kronecker hj
  have hi : (P ⊗ₖ J) * (P ⊗ₖ J) = P ⊗ₖ J := by
    rw [← Matrix.mul_kronecker_mul,show P * P = P from (patch_eq hf).1,
      show J * J = J from Matrix.one_mul _]
  have ht : Commute (F ⊗ₖ J) D := respects_commute hl (reference_positive hy) hd
  have ht' : Commute (P ⊗ₖ J) D := by
    have hq := (hf.kronecker hj.posSemidef).isHermitian
    have he := cfc_intertwines hq hq ht.eq nullWeight
    rw [repeated A hf.isHermitian] at he
    exact he
  have hr' : (F ⊗ₖ J) * D = gramSum K (reference m Y) := ht.eq.trans (respects_total hl)
  have hz : (P ⊗ₖ J) * (combine K Y * (combine K Y)ᴴ) = 0 := by
    rw [← Matrix.mul_assoc,show (P ⊗ₖ J)*combine K Y = 0 from patch_kills K Y,Matrix.zero_mul]
  have ha₁ : 1 ≤ 2/x := (le_div_iff₀ hx).mpr (by linarith)
  have hn := ratio_large (I := I) ha ha' ha₁
  have hb : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have h := compare (hp.kronecker hj.posSemidef) hi hu (labels_definite hd) ht ht'
    (posSemidef_self_mul_conjTranspose _) hz (inv_pos.mpr (zero_lt_one.trans_le hn))
    (inv_le_one_of_one_le₀ hn) hb
    (by rw [hr']; exact output_lower hg ha ha' ha₁ (reference_positive hy) (reference_upper hx hx' hc))
    (by rw [hr']; exact output_upper K (fun i => reference_lower i)) (patch_kills K Z)
  have he : Respects K (fun i => cfc Real.log (reference m Y i)) (fun b => cfc Real.log (L b)) :=
    fun i b e h₀ => congrArg (cfc Real.log) (hl i b e h₀)
  rw [← Matrix.add_kronecker,repeated A (patch_definite hf).isHermitian,
    on_labels (fun b => (hd b).isHermitian),Matrix.add_mul,← he.combine_act] at h
  exact h

end StrongAdditivity.RelativeLog
