import StrongAdditivity.ProbeObjective
import StrongAdditivity.PenaltyScore

/-! # The exact quadratic cost after truncation and normalization -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {u : Regulation I} (o : Ordering u) {C : CMatrix I} {p : ℝ} (c : ℝ)

def prices (o : Ordering u) (c p : ℝ) (i : I) :=
  c + u.ε * (2 * correction p - fee o i)

def adjustedCost (o : Ordering u) (C : CMatrix I) (c p : ℝ) := C + diagC (prices o c p)

omit [Fintype I] in
theorem adjusted_hermitian (hc : C.IsHermitian) (p : ℝ) :
    (adjustedCost o C c p).IsHermitian := hc.add (diagC_herm _)

omit [Fintype I] in
theorem adjusted_linked (hc : LinkedCost u.row u.col C) (p : ℝ) :
    LinkedCost u.row u.col (adjustedCost o C c p) := by
  intro i j hij
  by_cases h : i = j
  · exact ⟨.inl h,.inl h⟩
  exact hc i j (fun he => hij (by simp [adjustedCost,diagC,h,he]))

def chargeBound (o : Ordering u) (C : CMatrix I) (c : ℝ) :=
  costSize C + ∑ i, (|c| + u.ε * (10 + |fee o i|))

theorem cost_bound (C : CMatrix I) (hp : 0 < p) :
    costSize (adjustedCost o C c p) ≤ chargeBound o C c := by
  unfold chargeBound costSize
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : |prices o c p i| ≤ |c| + u.ε * (10 + |fee o i|) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos u.pos]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ u.pos.le)
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [correction_bound hp]
  apply le_trans _ (add_le_add le_rfl he)
  have hd : (∑ j, ‖diagC (prices o c p) i j‖) = |prices o c p i| := by
    rw [Finset.sum_eq_single i]
    · simp [diagC]
    · intro j _ h
      simp [diagC,Ne.symm h]
    · simp
  rw [← hd,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => norm_add_le _ _

omit [DecidableEq A] in
theorem cost_diag (C : CMatrix I) (b : I → ℝ) (Y : I → CMatrix A) :
    (blockCost (C + diagC b) Y).re =
      (blockCost C Y).re + ∑ i, b i * hsSq (Y i) := by
  simp only [blockCost,diagC,Matrix.add_apply,Matrix.diagonal_apply,add_mul,ite_mul,
    zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,
    Complex.add_re,Complex.re_sum,Complex.re_ofReal_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsInner,hsSq,Matrix.trace_mul_comm]

omit [DecidableEq A] in
theorem adjusted_value (C : CMatrix I) (Y : I → CMatrix A) (p : ℝ) :
    (blockCost (adjustedCost o C c p) Y).re =
      (blockCost C Y).re + c * tupleMass Y +
      u.ε * (2 * correction p * tupleMass Y - ∑ i, fee o i * hsSq (Y i)) := by
  rw [adjustedCost,cost_diag,tupleMass_eq]
  simp only [HS_sq,prices,add_mul,sub_mul,mul_assoc,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

end StrongAdditivity.IntegralProbe
