import StrongAdditivity.LinkPhase
import StrongAdditivity.PhaseDomain

/-! # The phase bound at a constrained maximum -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Filter Topology
open scoped Kronecker MatrixOrder ComplexOrder

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {K : I → Matrix B E ℂ} {C : CMatrix I} {a b c δ : ℝ}

def GramLowerBound (K : I → Matrix B E ℂ) (a : ℝ) :=
  ∀ {D F : Type} [Fintype F] (Y : I → Matrix D F ℂ) (i : I),
    (K i * (K i)ᴴ) ⊗ₖ (a • (Y i * (Y i)ᴴ)) ≤ combine K Y * (combine K Y)ᴴ

structure RegularCoefficients (K : I → Matrix B E ℂ) (a : ℝ) : Prop where
  pos : 0 < a
  orthogonal : OrthogonalMap K (fun _ => 1)
  left : GramLowerBound K a
  right : GramLowerBound (adjBlocks K) a

omit [DecidableEq B] [DecidableEq E] in
theorem RegularCoefficients.adj (h : RegularCoefficients K a) :
    RegularCoefficients (adjBlocks K) a := by
  refine ⟨h.pos,?_,h.right,by rw [adjBlocks_adj]; exact h.left⟩
  intro i j
  rw [adjBlocks,adjBlocks,hsInner_adj,h.orthogonal]
  by_cases hij : j = i
  · subst j; rfl
  · rw [ite_eq_right hij,ite_eq_right (Ne.symm hij)]

namespace Regulation

def PhaseBudget (u : Regulation I) (K : I → Matrix B E ℂ) (C : CMatrix I) (a c b : ℝ) :=
  ∀ i, c+2+(C i i).re - G (K i) - Real.log a ≤ u.ε * b

variable {u : Regulation I}

omit [Fintype I] [DecidableEq I] in
theorem PhaseBudget.adj (h : u.PhaseBudget K C a c b) :
    u.swap.PhaseBudget (adjBlocks K) Cᵀ a c b := by
  intro i
  rw [Matrix.transpose_apply,adjBlocks,G_adj]
  exact h i

omit [DecidableEq E] [DecidableEq I] in
theorem phaseBudget_exists (u : Regulation I) (K : I → Matrix B E ℂ) (C : CMatrix I) (a c : ℝ) :
    ∃ b, 0 < b ∧ u.PhaseBudget K C a c b := by
  let f := fun i => c+2+(C i i).re - G (K i) - Real.log a
  have h₀ : 0 ≤ ∑ i, |f i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(1 + ∑ i, |f i|) / u.ε, div_pos (by positivity) u.pos, ?_⟩
  intro i
  rw [mul_div_cancel₀ _ u.pos.ne']
  exact (le_abs_self (f i)).trans ((Finset.single_le_sum (f := fun i => |f i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))

variable [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F] {N : ℕ} {Y : I → Matrix D F ℂ}

omit [DecidableEq E] in
theorem Peak.phaseBound (h : u.Peak K C c N δ Y) (hk : RegularCoefficients K a)
    (hc : C.IsHermitian) (hb : u.PhaseBudget K C a c b) (i : I) :
    PhaseBound ((Y i)ᴴ * Y i) (u.colGradient N Y i) b := by
  intro P hp
  have h₁ := objective_phase Y i hc hp (hk.orthogonal.weight i) (pd_of_lower h.pos (h.lower i).1)
    hk.pos (hk.left Y i)
  have h₂ := u.penalty_phase N Y i h.pos (h.lower i).2 hp
  have h₃ := (h₁.add (h₂.mul_const u.pos.le)).add
    (LowerCurve.quadratic 0 (-((c+2) * phaseMass Y i P)))
  have h₄ := h₃.nonpos (by
    filter_upwards [h.variation i hp] with t ht
    rw [vary_zero]
    simp only [score] at ht
    linarith)
  rw [trPair_sub] at h₄
  have h₅ := mul_le_mul_of_nonneg_right (hb i) (phaseMass_nonneg Y i hp)
  unfold phaseMass at h₄ h₅
  apply le_of_mul_le_mul_left _ u.pos
  linarith only [h₄,h₅]

end Regulation
end StrongAdditivity
