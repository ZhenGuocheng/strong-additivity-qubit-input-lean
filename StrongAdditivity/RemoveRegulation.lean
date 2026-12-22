import StrongAdditivity.ScalarError

/-! # Simultaneous removal of the flag and penalty for rectangular blocks -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {o : Ordering u}
    {a c : ℝ}
variable [Nonempty I]

/-- Remove the two regularizations together, with a single pair of small parameters
working for every dimension. -/
theorem remove_regulation (u : Regulation I) (hk : OrthogonalMap K (fun _ => 1))
    (hc : C.IsHermitian) (hs : SingleCycle u.row u.col)
    (hd : ∀ a : ℝ, 0 < a → a ≤ 1/2 → ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      CycleData (u.tune t ht) (flagged a K) C a)
    {Y : I → CMatrix A} (hy : tupleMass Y = 1) :
    ∃ x : PureVector I, J₀ K C Y ≤ Jscalar K C x.amp := by
  obtain ⟨x,hx⟩ := hk.scalar_max C
  refine ⟨x,?_⟩
  have hm := ((totalError_limit I B).const_mul 2).const_add (Jscalar K C x.amp)
  rw [mul_zero,add_zero] at hm
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have ha := hp.and (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  have hb := hp.and (ht.eventually (gt_mem_nhds zero_lt_one))
  apply ge_of_tendsto hm
  filter_upwards [tendsto_fst.eventually ha,tendsto_snd.eventually hb] with p h₁ h₂
  have h := hd p.1 h₁.1 (le_of_lt h₁.2) p.2 h₂.1 (le_of_lt h₂.2)
  obtain ⟨o⟩ := ordering_exists (u.tune p.2 h₂.1)
  have he := (delta_bounds o hk h₁.1.le h.small hc).2
  exact (scalar_error o hk h₁.1 (le_of_lt h₁.2) h hs hx hy).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left he zero_le_two))

theorem rectangular {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    (u : Regulation I) (V : ReferenceIsometry I (B × E))
    (hc : C.IsHermitian) (hs : SingleCycle u.row u.col)
    (hd : ∀ a : ℝ, 0 < a → a ≤ 1/2 → ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      CycleData (u.tune t ht) (flagged a (columns V)) C a)
    (y : PureVector (I × (D × F))) :
    ∃ x : PureVector I, blockObjective V C y ≤ scalarObjective V C x := by
  obtain ⟨w,hw⟩ := pad_square V y
  rw [← hw,← J₀_eq]
  simp_rw [← Jscalar_eq]
  exact remove_regulation u (columns_orthogonal V) hc hs hd (blocks_unit w)

end StrongAdditivity.IntegralProbe
