import StrongAdditivity.LinkPressure
import StrongAdditivity.ProbeMean
import StrongAdditivity.IntegralScore

/-! # Uniform pressure at a fixed-size maximum of the continuous objective -/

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

/-- Attainment in the chosen block size. The inequality is homogeneous,
so variations are not required to stay on the unit sphere. -/
structure Attains (o : Ordering u) (K : I → Matrix B E ℂ) (C : CMatrix I)
    (Y : I → CMatrix A) : Prop where
  unit : tupleMass Y = 1
  best : ∀ X : I → CMatrix A, objective o K C X ≤ objective o K C Y * tupleMass X

omit [DecidableEq I] [DecidableEq E] in
theorem Attains.max (h : Attains o K C Y) (X : I → CMatrix A) :
    objective o K C X - objective o K C Y * tupleMass X ≤
      objective o K C Y - objective o K C Y * tupleMass Y := by
  rw [h.unit,mul_one,sub_self]
  exact sub_nonpos.mpr (h.best X)

def allowance (o : Ordering u) (C : CMatrix I) (a d : ℝ) (i : I) :=
  (Real.log a - d - (C i i).re) + u.ε * (4*probeLoss o + fee o i)

def Budget (o : Ordering u) (_K : I → Matrix B E ℂ) (C : CMatrix I) (a c b : ℝ) : Prop :=
  ∀ i, c - allowance o C a (Fintype.card B) i ≤ u.ε * b ∧
    c - allowance o Cᵀ a (Fintype.card E) i ≤ u.ε * b

omit [DecidableEq B] [DecidableEq E] in
theorem budget_exists (o : Ordering u) (K : I → Matrix B E ℂ) (C : CMatrix I) (a c : ℝ) :
    ∃ b : ℝ, 0 < b ∧ Budget o K C a c b := by
  let f := fun i => c - allowance o C a (Fintype.card B) i
  let g := fun i => c - allowance o Cᵀ a (Fintype.card E) i
  let j := fun i => |f i|+|g i|
  have hn (i) : 0 ≤ j i := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have ht : 0 ≤ ∑ i, j i := Finset.sum_nonneg fun i _ => hn i
  refine ⟨(1 + ∑ i, j i) / u.ε, div_pos (by positivity) u.pos, ?_⟩
  intro i
  rw [mul_div_cancel₀ _ u.pos.ne']
  have hh := (Finset.single_le_sum (f := j) (fun k _ => hn k) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)
  exact ⟨(le_abs_self (f i)).trans ((le_add_of_nonneg_right (abs_nonneg (g i))).trans hh),
    (le_abs_self (g i)).trans ((le_add_of_nonneg_left (abs_nonneg (f i))).trans hh)⟩

theorem Attains.pressure (h : Attains o K C Y) (hk : RegularCoefficients K a)
    (ha : a ≤ 1) (hc : C.IsHermitian) (hb : Budget o K C a c b) (hu : objective o K C Y ≤ c) :
    Pressure u Y b ∧ Pressure u.swap (adjBlocks Y) b := by
  constructor
  · apply pressure_of_max (c := objective o K C Y)
      (f := fun X => J₀ K C X + u.ε * pairObjective o X)
      (k := allowance o C a (Fintype.card B))
    · intro X
      have hh := h.max X
      unfold objective at hh ⊢
      linarith only [hh]
    · intro j V hv
      exact (hv.base_mean hk ha hc).add ((hv.pair o).smul u.pos.le)
    exact fun j => (sub_le_sub hu le_rfl).trans (hb j).1
  apply pressure_of_max (c := objective o K C Y)
    (f := fun X => J₀ (adjBlocks K) Cᵀ X + u.ε * pairObjective o (adjBlocks X))
    (k := allowance o Cᵀ a (Fintype.card E))
  · intro X
    have h₁ : J₀ K C (adjBlocks X) = J₀ (adjBlocks K) Cᵀ X := by
      rw [← J₀_adj K C (adjBlocks X),adjBlocks_adj]
    have h₂ : penalty u (adjBlocks X) (Ioc 0 1) = penalty u.swap X (Ioc 0 1) := by
      rw [penalty,adjBlocks_adj,add_comm]; rfl
    have h₃ : penalty u.swap (adjBlocks Y) (Ioc 0 1) = penalty u Y (Ioc 0 1) := by
      rw [penalty,adjBlocks_adj,add_comm]; rfl
    have hh := h.max (adjBlocks X)
    simp only [objective,h₁,h₂,tupleMass_adj] at hh
    rw [J₀_adj,adjBlocks_adj,h₃,tupleMass_adj]
    unfold objective
    rw [show u.swap.ε = u.ε from rfl]
    linarith only [hh]
  · intro j V hv
    exact (hv.base_mean hk.adj ha hc.transpose).add ((hv.adj_pair o).smul u.pos.le)
  exact fun j => (sub_le_sub hu le_rfl).trans (hb j).2

end StrongAdditivity.IntegralProbe
