import StrongAdditivity.OptimalPhaseBound
import StrongAdditivity.BlockOrder

/-! # Uniform two-sided trace tails for all near-optimal constrained maxima -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I D F B E : Type} [Fintype I] [Fintype D] [Fintype F]
    {Y : I → Matrix D F ℂ} {a b c δ L r : ℝ} {N : ℕ}

theorem hsSq_le_mass (Y : I → Matrix D F ℂ) (i : I) : hsSq (Y i) ≤ tupleMass Y := by
  rw [tupleMass_eq, ← HS_sq]
  exact Finset.single_le_sum (f := fun j => HS (Y j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

namespace Regulation

def Cutoff (u : Regulation I) (b δ : ℝ) (N : ℕ) := 2*(u.p/u.q)^N ≤ 2*b*δ

variable {u : Regulation I}

omit [Fintype I] in
theorem cutoff_above (u : Regulation I) (hb : 0 < b) (hδ : 0 < δ) (k : ℕ) :
    ∃ N ≥ k, u.Cutoff b δ N := by
  have hpq := (div_lt_one u.q_pos).mpr u.pq
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (mul_pos hb hδ) hpq
  have he := pow_le_pow_of_le_one (div_pos u.p_pos u.q_pos).le hpq.le (le_max_right k n)
  exact ⟨max k n, le_max_left _ _,by rw [Cutoff]; linarith⟩

variable [DecidableEq D] [DecidableEq F]

theorem Cutoff.col (h : u.Cutoff b δ N) (hb : 0 < b) (hy : GramFloor δ Y)
    (hm : tupleMass Y ≤ 2) (i j : I) :
    (u.p/u.q)^N • ((Y j)ᴴ * Y j) ≤ (2*b) • ((Y i)ᴴ * Y i) := by
  have hl := gram_trace_bound (Y j)ᴴ
  rw [Matrix.conjTranspose_conjTranspose, ← HS_sq, HS_adj, HS_sq] at hl
  have h₁ := hl.trans (smul_le_smul_of_nonneg_right ((hsSq_le_mass Y j).trans hm) zero_le_one)
  have h₂ := smul_le_smul_of_nonneg_left h₁ (pow_nonneg (div_pos u.p_pos u.q_pos).le N)
  refine h₂.trans (le_trans ?_ (smul_le_smul_of_nonneg_left (hy i).2 (by positivity : 0 ≤ 2*b)))
  rw [smul_smul,smul_smul,mul_comm _ 2]
  exact smul_le_smul_of_nonneg_right h zero_le_one

def SideTail (m : Matching I) (p r L : ℝ) (Y : I → Matrix D F ℂ) :=
  ∀ (i : I) (n : ℕ), excess ((Y i)ᴴ * Y i) ((Y (m.mate i))ᴴ * Y (m.mate i)) (p^n) ≤
    L * r^n * ((Y (m.mate i))ᴴ * Y (m.mate i)).trace.re

def Tails (u : Regulation I) (r L : ℝ) (Y : I → Matrix D F ℂ) :=
  SideTail u.col u.p r L Y ∧ SideTail u.row u.p r L (adjBlocks Y)

variable [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {K : I → Matrix B E ℂ} {C : CMatrix I}

theorem peak_tail (u : Regulation I) (hk : RegularCoefficients K a)
    (hc : C.IsHermitian) (hbudget : u.PhaseBudget K C a c b) (hb : 0 < b) (hr : 0 < r) :
    ∃ L : ℝ, 0 < L ∧ ∀ (D F : Type) [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
      (Y : I → Matrix D F ℂ) (N : ℕ) (δ : ℝ),
      u.Cutoff b δ N → u.Peak K C c N δ Y → u.Tails r L Y := by
  obtain ⟨L,hL,h⟩ := rapid_of_link u.narrow u.small u.pq u.decay hb hr
  refine ⟨L,hL,?_⟩
  intro D F _ _ _ _ Y N δ hN hy
  constructor
  · intro i
    exact h F _ _ (pd_of_lower hy.pos (hy.lower i).2)
      (posSemidef_conjTranspose_mul_self _).nonneg N (hN.col hb hy.lower hy.interior.le i _)
      (hy.phaseBound hk hc hbudget i)
  · intro i
    have h' := hy.adj
    exact h D _ _ (pd_of_lower h'.pos (h'.lower i).2)
      (posSemidef_conjTranspose_mul_self _).nonneg N (hN.col hb h'.lower h'.interior.le i _)
      (h'.phaseBound hk.adj hc.transpose hbudget.adj i)

end Regulation
end StrongAdditivity
