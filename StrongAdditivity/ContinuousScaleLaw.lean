import StrongAdditivity.IntegralScore
import StrongAdditivity.LinkTotal
import StrongAdditivity.ScoreScale

/-! # Quadratic homogeneity of the complete variational objective -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Kronecker
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {Y : I → CMatrix A} {i : I} {W : CMatrix A}
variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {o : Ordering u}
    {c a b δ : ℝ}
variable (Y : I → CMatrix A) (r : ℝ)

theorem gain_scale (S : GainMap I) :
    S.value (r • Y) = r^2 * S.value Y := by
  unfold GainMap.value blockGain
  rw [combine_smul,G_real_scale,← HS_sq,S.orthogonal.HS_sq_combine]
  simp only [Pi.smul_apply,G_real_scale,← HS_sq,mul_add,Finset.sum_add_distrib,Finset.mul_sum,
    mul_sub]
  have he : (∑ i, S.q i * (phi (r^2) * HS (Y i)^2)) =
      ∑ i, phi (r^2) * (S.q i * HS (Y i)^2) := Finset.sum_congr rfl fun i _ => by ring
  have hf : (∑ i, S.q i * (r^2 * G (Y i))) = ∑ i, r^2 * (S.q i * G (Y i)) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [he,hf]
  ring

theorem probe_scale (S : Parameter → GainMap I) :
    value (probeAverage S) (r • Y) = r^2 * value (probeAverage S) Y := by
  unfold value probeAverage integrate
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by simp only [gain_scale,mul_left_comm (probeDensity p) (r^2)]

theorem pair_scale (o : Ordering u) :
    pairObjective o (r • Y) = r^2 * pairObjective o Y := by
  have hv (Z : I → CMatrix A) : value (probeSum o) Z =
      (∑ i ∈ o.rows, value (probeAverage (horizontal u i)) Z) +
      (∑ i ∈ o.cols, value (probeAverage (vertical u i)) Z) := rfl
  rw [fee_identity,fee_identity,hv,hv]
  have he (i) : fee o i * hsSq ((r • Y) i) = r^2 * (fee o i * hsSq (Y i)) := by
    rw [Pi.smul_apply,← HS_sq,HS_smul,mul_pow,sq_abs,HS_sq,mul_left_comm]
  simp only [probe_scale,he,← Finset.mul_sum]
  ring

theorem link_scale {X Z : CMatrix A} (hx : 0 ≤ X) (hz : 0 ≤ Z) :
    link (r • X) (r • Z) = r * link X Z := by
  have hh {P Q : CMatrix A} (hp : 0 ≤ P) (hq : 0 ≤ Q) (t : ℝ) :
      mixGain (r • P) (t • r • Q) = r * mixGain P (t • Q) := by
    rw [smul_comm t r]
    exact mixGain_scale (nonneg_iff_posSemidef.mp hp).isHermitian
      ((nonneg_iff_posSemidef.mp hq).isHermitian.smul (show IsSelfAdjoint t from rfl)) r
  unfold link
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t => by
    simp only [gainBoth,hh hx hz,hh hz hx,← mul_add,mul_left_comm (density t) r])

omit [DecidableEq I] in
theorem penalty_scale (u : Regulation I) :
    penalty u (r • Y) (Ioc 0 1) = r^2 * penalty u Y (Ioc 0 1) := by
  have hl (i) : rowG (r • Y) i = r^2 • rowG Y i := by
    rw [rowG,rowG,Pi.smul_apply,conjTranspose_smul,star_trivial,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,sq]
  have hr (i) : colG (r • Y) i = r^2 • colG Y i := by
    rw [colG,colG,Pi.smul_apply,conjTranspose_smul,star_trivial,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,sq]
  simp only [penalty_link,Matching.sumPairs,Matching.total,hl,hr,
    link_scale _ (rowG_pos _ _) (rowG_pos _ _),link_scale _ (colG_pos _ _) (colG_pos _ _),
    ← Finset.mul_sum]
  ring

omit [DecidableEq E] in
theorem objective_scale (o : Ordering u) (hk : OrthogonalMap K (fun _ => 1))
    (hc : C.IsHermitian) :
    objective o K C (r • Y) = r^2 * objective o K C Y := by
  rw [objective,objective,J₀_scale hk hc,penalty_scale,pair_scale]
  ring

omit [DecidableEq E] in
theorem homogeneous_bound (hk : OrthogonalMap K (fun _ => 1)) (hc : C.IsHermitian)
    (h : ∀ Z : I → CMatrix A, tupleMass Z = 1 → objective o K C Z ≤ c) :
    objective o K C Y ≤ c * tupleMass Y := by
  rcases (tupleMass_nonneg Y).eq_or_lt with h₀|h₀
  · have he := objective_scale Y 0 o hk hc
    rw [zero_smul,zero_pow (by decide : 2 ≠ 0),zero_mul] at he
    rw [← h₀,mul_zero,tupleMass_zero h₀.symm,he]
  let t := (√(tupleMass Y))⁻¹
  have ht : 0 < t^2 := by unfold t; positivity
  have hm : t^2 * tupleMass Y = 1 := by
    unfold t
    rw [inv_pow,Real.sq_sqrt h₀.le,inv_mul_cancel₀ h₀.ne']
  have hb := h _ ((tupleMass_scale Y t).trans hm)
  rw [objective_scale Y t o hk hc] at hb
  apply le_of_mul_le_mul_left _ ht
  rwa [mul_left_comm (t^2) c,hm,mul_one]

end StrongAdditivity.IntegralProbe
