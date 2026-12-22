import StrongAdditivity.ProbeProducts
import StrongAdditivity.LogOrder
import StrongAdditivity.LinkCommutator

/-! # The logarithmic commutator in the unscaled integral -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

variable {i k : I} {Y N : I → CMatrix A} (z : Parameter)

def liftPair (N : I → CMatrix A) (i k : I) (b : Bool) := N (if b then k else i)

omit [Fintype I] [Fintype A] [DecidableEq A] in
theorem row_respects (h : i ≠ k) (hn : N k = N i) :
    Respects (rowMap h z).K N (liftPair N i k) := by
  intro l b e hl
  change slots i k (row z false) (row z true) l b e ≠ 0 at hl
  by_cases hi : l = i
  · cases b <;> simp [liftPair,hi,hn]
  by_cases hk : l = k
  · cases b <;> simp [liftPair,hk,hn]
  exact (hl (by rw [slots_zero hi hk]; rfl)).elim

omit [Fintype I] [Fintype A] [DecidableEq A] in
theorem col_respects (h : i ≠ k) :
    Respects (colMap h z).K N (liftPair N i k) := by
  intro l b e hl
  change slots i k (column z false) (column z true) l b e ≠ 0 at hl
  by_cases hi : l = i
  · subst l
    rw [slots_left h] at hl
    cases b
    · rfl
    · exact (hl (column_off z false e)).elim
  by_cases hk : l = k
  · subst l
    rw [slots_right h] at hl
    cases b
    · exact (hl (column_off z true e)).elim
    · rfl
  exact (hl (by rw [slots_zero hi hk]; rfl)).elim

theorem doubled_comm (X M : CMatrix A) (hu : IsUnit ((2:ℝ) • X)) :
    commMat (logLeft ((2:ℝ) • X)) M * ((2:ℝ) • X) =
      (2:ℝ) • logDiff X (M * X) := by
  have hx : IsUnit X := by
    have ht := unit_scale hu (by norm_num : (0:ℝ) < 1/2)
    rwa [smul_smul,show (1:ℝ)/2 * 2 = 1 by norm_num,one_smul] at ht
  have he : logLeft X * X = X * logRight X := gram_intertwines X Real.log
  have hl : logLeft ((2:ℝ) • X) = Real.log 4 • (1 : CMatrix A) + logLeft X := by
    rw [logLeft,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      show (2:ℝ)*2 = 4 by norm_num,log_scale (gram_positive hx) (by norm_num)]
    rfl
  simp only [hl,commMat,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,add_sub_add_left_eq_sub,Matrix.sub_mul,
    logDiff,Matrix.mul_assoc,he]

/-- The matrix inside the Hilbert–Schmidt norm in Lemma S4. -/
def defect (P : (I → CMatrix A) → CMatrix (Bool × A)) (Y N : I → CMatrix A) (i k : I) :=
  commMat (logLeft (P Y)) (labelOp (liftPair N i k)) * P Y -
    P (omegaBlocks Y (act N Y))

omit [DecidableEq I] in
theorem defect_eq {K : I → CMatrix Bool}
    {P : (I → CMatrix A) → CMatrix (Bool × A)}
    (hp : ∀ Z, (2:ℝ) • combine K Z = P Z)
    (hu : IsUnit (P Y)) (hm : Respects K N (liftPair N i k)) :
    defect P Y N i k =
      (2:ℝ) • (logDiff (combine K Y) (combine K (act N Y)) -
        combine K (omegaBlocks Y (act N Y))) := by
  rw [← hp] at hu
  rw [defect,← hp,← hp,doubled_comm _ _ hu,hm.combine_act,smul_sub]

end StrongAdditivity.IntegralProbe
