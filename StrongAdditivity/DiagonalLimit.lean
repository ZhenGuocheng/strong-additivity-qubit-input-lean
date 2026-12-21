import StrongAdditivity.ShiftedCost
import StrongAdditivity.ScoreSupremum

/-! # Scalar domination from near-optimal tuples with small diagonal error -/

noncomputable section
namespace StrongAdditivity.Regulation
open QIT Matrix Filter Topology

variable {I B E A : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] (u : Regulation I)
    {K : I → Matrix B E ℂ} {C : CMatrix I} {x : PureVector I}

def Approximable (K : I → Matrix B E ℂ) (C : CMatrix I) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D)
    (Y : I → CMatrix D) (N : ℕ) (z : D → I → ℂ),
    1/2 ≤ tupleMass Y ∧ tupleMass Y ≤ 2 ∧
    u.optimum K C * tupleMass Y - η ≤ u.score K C N Y ∧
    tupleMass (diagonalTuple z - Y) ≤ η^2

theorem optimum_upper (hk : OrthogonalMap K (fun _ => 1)) (hc : C.IsHermitian)
    (hx : ∀ z : PureVector I, Jscalar K C z.amp ≤ Jscalar K C x.amp)
    (h : u.Approximable K C) :
    u.optimum K C ≤ Jscalar K C x.amp + u.ε * (2 * u.penaltyFactor) := by
  by_contra! hlt
  let g := u.optimum K C - (Jscalar K C x.amp + u.ε * (2 * u.penaltyFactor))
  let L := objectiveFactor B (C + Jscalar K C x.amp • 1)
  have hg : 0 < g := sub_pos.mpr hlt
  have ht : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h₁ : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have h₂ := ht.const_mul (1+L)
  rw [mul_zero] at h₂
  obtain ⟨η,hη,hη',he⟩ := (h₁.and ((ht.eventually (gt_mem_nhds zero_lt_one)).and
    (h₂.eventually (gt_mem_nhds (half_pos hg))))).exists
  change (1+L)*η < g/2 at he
  obtain ⟨D,_,_,Y,N,z,hm,hm',hy,hd⟩ := h η hη
  have h₃ := near_diagonal_upper hk hc hx (by linarith : 0 < tupleMass Y) hm'
    hη (le_of_lt hη') hd
  have h₄ := mul_le_mul_of_nonneg_left (u.penalty_bounds N Y).2 u.pos.le
  have h₅ := mul_le_mul_of_nonneg_left hm hg.le
  rw [score] at hy
  unfold L g at *
  linarith only [h₃,h₄,h₅,he,hy]

def tune (t : ℝ) (ht : 0 < t) : Regulation I := { u with ε := t, pos := ht }

theorem remove_penalty (hk : OrthogonalMap K (fun _ => 1)) (hc : C.IsHermitian)
    (h : ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 → (u.tune t ht).Approximable K C)
    (Y : I → CMatrix A) (hy : tupleMass Y = 1) :
    ∃ x : PureVector I, J₀ K C Y ≤ Jscalar K C x.amp := by
  obtain ⟨x,hx⟩ := hk.scalar_max C
  refine ⟨x,?_⟩
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have h₂ := (ht.mul_const (2 * u.penaltyFactor)).const_add (Jscalar K C x.amp)
  rw [zero_mul,add_zero] at h₂
  apply ge_of_tendsto h₂
  filter_upwards [h₁,ht.eventually (gt_mem_nhds zero_lt_one)] with t ht' ht₁
  let v := u.tune t ht'
  have hp := v.optimum_upper hk hc hx (h t ht' (le_of_lt ht₁))
  exact le_trans (le_add_of_nonneg_right (mul_nonneg v.pos.le (v.penalty_bounds 0 Y).1))
    ((v.unit_le_optimum hk C hy 0).trans hp)

end StrongAdditivity.Regulation
