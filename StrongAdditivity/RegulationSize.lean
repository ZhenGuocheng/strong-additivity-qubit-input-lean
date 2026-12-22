import StrongAdditivity.ProbeMagnitude
import StrongAdditivity.ContinuousScaleLaw

/-! # Dimension-independent bounds for the exact regularized functional -/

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

theorem pair_size (o : Ordering u) (hy : tupleMass Y ≤ 1) :
    |pairObjective o Y| ≤ 16 * Fintype.card I := by
  have hr (i) : |iterated (rowGain Y i (u.row.mate i))| ≤ 8 := by
    apply laplace_mean _ (row_gain_bound hy i _)
    simp_rw [show rowGain Y i (u.row.mate i) =
      (fun z => unscaled (horizontal u i z) Y) from funext fun z => row_gain Y z (u.row.ne i).symm]
    exact (probe_gain (joint_row _) (row_charges _) Y).1
  have hc (i) : |iterated (colGain Y i (u.col.mate i))| ≤ 8 := by
    apply laplace_mean _ (col_gain_bound hy i _)
    simp_rw [show colGain Y i (u.col.mate i) =
      (fun z => unscaled (vertical u i z) Y) from funext fun z => col_gain Y z (u.col.ne i).symm]
    exact (probe_gain (joint_col _) (col_charges _) Y).1
  have hh (s : Finset I) (f : I → ℝ) (hf : ∀ i, |f i| ≤ 8) :
      |∑ i ∈ s, f i| ≤ Fintype.card I * (8:ℝ) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (fun i _ => hf i)).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) (by norm_num)
  rw [pairObjective]
  exact (abs_add_le _ _).trans ((add_le_add (hh o.rows _ hr) (hh o.cols _ hc)).trans_eq (by ring))

def regulationSize (I : Type) [Fintype I] := (8*(64/31) + 16) * (Fintype.card I : ℝ)

omit [DecidableEq I] in
theorem penalty_size (u : Regulation I) (hy : tupleMass Y ≤ 1) :
    0 ≤ penalty u Y (Ioc 0 1) ∧ penalty u Y (Ioc 0 1) ≤
      Fintype.card I * (8 * (64/31)) := by
  have hh := penalty_tail u Y (by norm_num : (0:ℝ) < 1) le_rfl
  have he : penalty u Y (Ioc 1 1) = 0 := by simp [penalty,side,mixInt]
  rw [cutoff,one_pow,he,sub_zero,one_pow,mul_one] at hh
  exact ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))⟩

omit [DecidableEq E] in
theorem objective_close (o : Ordering u) (K : I → Matrix B E ℂ) (C : CMatrix I)
    (hy : tupleMass Y ≤ 1) :
    |objective o K C Y - J₀ K C Y| ≤ u.ε * regulationSize I := by
  obtain ⟨hp,hu⟩ := penalty_size u hy
  rw [objective,add_sub_cancel_left,abs_mul,abs_of_pos u.pos]
  apply mul_le_mul_of_nonneg_left _ u.pos.le
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg hp,regulationSize]
  linarith only [hu,pair_size o hy]

theorem upper_exists (o : Ordering u) (hk : OrthogonalMap K (fun _ => 1)) (C : CMatrix I) :
    ∃ b : ℝ, ∀ (A : Type) [Fintype A] [DecidableEq A] (Z : I → CMatrix A),
      tupleMass Z = 1 → objective o K C Z ≤ b := by
  obtain ⟨L,_,h⟩ := StrongAdditivity.cost_bound C
  have hh : ∀ i j, hsInner (K i) (K j) = (1 : CMatrix I) i j := by
    intro i j
    simp only [hk i j, Matrix.one_apply,Complex.ofReal_one]
  let V := isometryOfFrame K hh
  refine ⟨Real.log (Fintype.card I) + Real.log (Fintype.card B) + L + u.ε * regulationSize I,?_⟩
  intro A _ _ Z hz
  have hj := blockObjective_bounded V h (pack Z hz)
  rw [← J₀_eq,blocks_pack] at hj
  change |J₀ K C Z| ≤ _ at hj
  linarith only [(abs_le.mp hj).2,(abs_le.mp (objective_close o K C hz.le)).2]

end StrongAdditivity.IntegralProbe
