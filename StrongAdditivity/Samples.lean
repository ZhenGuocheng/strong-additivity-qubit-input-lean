import StrongAdditivity.ComparableApprox
import StrongAdditivity.DecayRules

/-! # Comparable invertible tuples and discrete near-maximizers -/

noncomputable section
namespace StrongAdditivity.Regulation
open Matrix QIT Filter Topology

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B]
    [Fintype E] {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I}

structure Sample (u : Regulation I) {B E : Type} [Fintype B] [DecidableEq B] [Fintype E]
    (K : I → Matrix B E ℂ) (C : CMatrix I) (j : ℕ) where
  n : ℕ
  large : j ≤ n
  A : Type
  [finite : Fintype A]
  [decideEq : DecidableEq A]
  Y : I → CMatrix A
  N : ℕ
  δ : ℝ
  pos : 0 < δ
  floor : GramFloor δ Y
  compare : ComparableGrams u.row.mate u.col.mate (u.p^n) Y
  lower : 1/2 ≤ tupleMass Y
  upper : tupleMass Y ≤ 2
  mass : |tupleMass Y-1| ≤ (u.p^n)^j

attribute [instance] Sample.finite Sample.decideEq

abbrev Samples (u : Regulation I) (K : I → Matrix B E ℂ) (C : CMatrix I) :=
  (j : ℕ) → u.Sample K C j

/-- The discrete objective is used only for the geometric approximation argument. -/
def Samples.Optimal (w : u.Samples K C) : Prop :=
  ∀ j, u.optimum K C * tupleMass (w j).Y - (u.p^(w j).n)^j ≤ u.score K C (w j).N (w j).Y

theorem samples_exist [DecidableEq I] [DecidableEq E] [Nonempty I] (u : Regulation I) {a : ℝ}
    (hk : RegularCoefficients K a) (hc : C.IsHermitian) :
    ∃ w : u.Samples K C, w.Optimal := by
  suffices h : ∀ j : ℕ, ∃ z : u.Sample K C j,
      u.optimum K C * tupleMass z.Y - (u.p^z.n)^j ≤ u.score K C z.N z.Y by
    choose w hw using h
    exact ⟨w,hw⟩
  intro j
  obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop j).and
    (u.comparable_approx hk hc (pow_pos u.p_pos j))).exists
  obtain ⟨A,_,_,Y,N,δ,_,hδ,hg,ho,hl,hu,hm,hq⟩ := h 0
  have he : (u.p^j)^n = (u.p^n)^j := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
  rw [he] at hm hq
  exact ⟨⟨n,hn,A,Y,N,δ,hδ,hg,ho,hl,hu,hm⟩,hq⟩

namespace Samples

variable (w : u.Samples K C)

def scale : DecayScale where
  x j := u.p^(w j).n
  pos _ := pow_pos u.p_pos _
  small _ := pow_le_one₀ u.p_pos.le u.small.le
  limit := (tendsto_pow_atTop_nhds_zero_of_lt_one u.p_pos.le u.small).comp
    (tendsto_atTop_mono (f := fun j : ℕ => j) (fun j => (w j).large) tendsto_id)

theorem fast_power : w.scale.Fast (fun j => w.scale.x j ^ j) :=
  w.scale.fast_shift (fun j => j) tendsto_id

theorem fast_mass : w.scale.Fast (fun j => tupleMass (w j).Y - 1) :=
  w.fast_power.of_bound (Eventually.of_forall fun j => (w j).mass)

theorem fast_gap [DecidableEq I] [DecidableEq E] (ho : w.Optimal)
    (hk : OrthogonalMap K (fun _ => 1)) (hc : C.IsHermitian) :
    w.scale.Fast (fun j => u.optimum K C * tupleMass (w j).Y - u.score K C (w j).N (w j).Y) := by
  apply w.fast_power.of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (sub_nonneg.mpr (u.score_le hk hc _ _))]
  exact sub_le_comm.mp (ho j)

end Samples
end StrongAdditivity.Regulation
