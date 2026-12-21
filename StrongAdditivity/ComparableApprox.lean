import StrongAdditivity.NearPeak
import StrongAdditivity.PeakRepair
import StrongAdditivity.ScoreDisplacement
import StrongAdditivity.GeometricLoss

/-! # Near-extremizers with comparable neighboring Grams -/

noncomputable section
namespace StrongAdditivity.Regulation
open Matrix QIT Filter Topology

variable {I B E : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] (u : Regulation I) {K : I → Matrix B E ℂ} {C : CMatrix I} {a : ℝ}

theorem comparable_approx (hk : RegularCoefficients K a) (hc : C.IsHermitian)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (Y : I → CMatrix D) (N : ℕ) (δ : ℝ),
        k ≤ N ∧ 0 < δ ∧ GramFloor δ Y ∧ ComparableGrams u.row.mate u.col.mate (u.p^n) Y ∧
        1/2 ≤ tupleMass Y ∧ tupleMass Y ≤ 2 ∧ |tupleMass Y-1| ≤ r^n ∧
        u.optimum K C * tupleMass Y - r^n ≤ u.score K C N Y := by
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hr zero_lt_one)
  obtain ⟨hsr,hs₁⟩ := lt_min_iff.mp hs'
  obtain ⟨b,_,ht,hp⟩ := u.near_peak_tails hk hc
  obtain ⟨L,hL,ht'⟩ := ht (s^2) (by positivity)
  let H := 8 * (Fintype.card I : ℝ) * L
  let M := objectiveFactor B C
  let c := u.optimum K C
  have hH : 0 ≤ H := by unfold H; positivity
  have hM : 0 ≤ M := objectiveFactor_nonneg B C
  have h₁ := (tendsto_pow_atTop_nhds_zero_of_lt_one hs.le hs₁).const_mul (1+H)
  have h₂ := (tendsto_pow_atTop_nhds_zero_of_lt_one u.p_pos.le u.small).const_mul 2
  rw [mul_zero] at h₁ h₂
  filter_upwards [h₁.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    h₂.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    geometric_absorb hs.le hsr (1+H), geometric_absorb hs.le hsr (1+|c| * H+M*√H)]
    with n h₁ h₂ h₃ h₄ k
  change (1+H)*s^n < 1/2 at h₁
  have hsn := pow_pos hs n
  have he : (s^2)^n = (s^n)^2 := by rw [← pow_mul, ← pow_mul,Nat.mul_comm]
  have he₁ : s^n ≤ 1 := pow_le_one₀ hs.le hs₁.le
  have he₂ : (s^2)^n ≤ 1 := by rw [he]; exact pow_le_one₀ hsn.le he₁
  obtain ⟨D,_,_,Y,N,δ,hN,hd,hy,ha,hx⟩ := hp k ((s^2)^n) (by positivity) he₂
  obtain ⟨W,hw,hc',hpen,hab,hb,hd'⟩ :=
    (ht' D Y N δ hd hy).repair (by positivity) hL hy.lower hy.interior.le n (le_of_lt h₂)
  rw [he] at ha hx hb hd'
  have hsmall : H*(s^n)^2 ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (show (s^n)^2 ≤ s^n by rw [sq]; exact mul_le_of_le_one_right hsn.le he₁) hH).trans
    linarith
  have hy' : 0 < tupleMass Y := by
    have hsn' : s^n < 1/2 := by linarith [mul_nonneg hH hsn.le]
    nlinarith
  have hlose := u.score_loss hk.orthogonal hc hy' hy.interior.le (hd'.trans hsmall) (hpen N)
  obtain ⟨hl,hu,hm,hscore⟩ :=
    repaired_loss hH hM hsn.le h₁.le ha hab hb hd' hx hlose
  exact ⟨D,inferInstance,inferInstance,W,N,δ,hN,hy.pos,hw,hc',hl,hu,hm.trans h₃,
    (sub_le_sub_left h₄ _).trans hscore⟩

end StrongAdditivity.Regulation
