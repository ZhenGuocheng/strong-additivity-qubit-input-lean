import StrongAdditivity.BinaryGrid

/-! # Attainment of the best coefficient at each fixed block size -/

noncomputable section
namespace StrongAdditivity.Binary
open QIT Matrix
open scoped MatrixOrder ComplexOrder

open scoped Matrix.Norms.Frobenius
variable {A B : Type} [Fintype A] [Fintype B]

theorem cont_sq : Continuous (hsSq (A := A) (B := B)) :=
  Complex.continuous_re.comp
    (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).matrix_trace

theorem cont_size : Continuous (size (A := A)) :=
  (cont_sq.comp continuous_fst).add (cont_sq.comp continuous_snd)

theorem compact_unit : IsCompact {T : Grid A | size T = 1} := by
  let _ : ProperSpace (Grid A) := FiniteDimensional.proper ℝ _
  apply (isCompact_closedBall (0 : Grid A) 1).of_isClosed_subset
    (isClosed_eq cont_size continuous_const)
  intro T h
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  change size T = 1 at h
  rw [size,← HS_sq,← HS_sq] at h
  change HS T.1 ≤ 1 ∧ HS T.2 ≤ 1
  constructor <;> nlinarith [sq_nonneg (HS T.1),sq_nonneg (HS T.2)]

omit [Fintype A] in
theorem cont_cell (p : Cell) : Continuous (fun T : Grid A => cell T.1 p) :=
  continuous_matrix fun i j => continuous_fst.matrix_elem (p.1,i) (p.2,j)

omit [Fintype A] in
theorem cont_strip (i : Bit) : Continuous (fun T : Grid A => strip T.2 i) :=
  continuous_matrix fun a j => continuous_snd.matrix_elem (i,a) j

omit [Fintype A] in
theorem cont_wide : Continuous (wide (A := A)) := by
  apply continuous_matrix
  intro i j
  cases j with
  | inl j => exact continuous_fst.matrix_elem i j
  | inr j => exact continuous_snd.matrix_elem i j

variable [DecidableEq A]

theorem Price.cont_score (u : Price) : Continuous (u.score (A := A)) := by
  unfold score gain localG cost
  refine ((continuous_G.comp cont_wide).sub
    ((continuous_finsetSum _ (fun p _ => continuous_G.comp (cont_cell p))).add
      (continuous_G.comp continuous_snd))).sub ?_
  exact (continuous_finsetSum _ fun p _ => continuous_const.mul (cont_sq.comp
    (cont_cell p))).add (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (cont_sq.comp (cont_strip i)))

def Optimal (u : Price) (c : ℝ) (T : Grid A) : Prop :=
  u.score T = c * size T

def Upper (u : Price) (c : ℝ) (A : Type) [Fintype A] [DecidableEq A] : Prop :=
  ∀ T : Grid A, u.score T ≤ c * size T

omit [DecidableEq A] in
theorem norm_grid {T : Grid A} (h : 0 < size T) : ∃ r : ℝ, 0 < r ∧ size (r • T) = 1 := by
  refine ⟨(Real.sqrt (size T))⁻¹,by positivity,?_⟩
  rw [scale_size,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

theorem Price.zero (u : Price) : u.score (0 : Grid A) = 0 := by
  simpa using u.scale_score (0 : Grid A) 0

theorem positive_peak {u : Price} {T : Grid A} (ht : 0 < u.score T) :
    ∃ c : ℝ, 0 < c ∧ Upper u c A ∧ ∃ S : Grid A, size S = 1 ∧ Optimal u c S := by
  have hn : 0 < size T := by
    by_contra! h
    rw [eq_zero (le_antisymm h (size_nn _))] at ht
    simp [Price.zero] at ht
  obtain ⟨r,hr,hs⟩ := norm_grid hn
  obtain ⟨S,hS,he⟩ := compact_unit.exists_isMaxOn ⟨r • T,hs⟩ u.cont_score.continuousOn
  change size S = 1 at hS
  have hc : 0 < u.score S := by
    apply lt_of_lt_of_le _ (he (show size (r • T) = 1 from hs))
    rw [u.scale_score]
    positivity
  refine ⟨u.score S,hc,?_,⟨S,hS,by rw [Optimal,hS,mul_one]⟩⟩
  intro W
  rcases (size_nn W).eq_or_lt with h|h
  · rw [eq_zero h.symm]
    simp [Price.zero,size,hsSq]
  obtain ⟨s,hs,hw⟩ := norm_grid h
  have h1 : u.score (s • W) ≤ u.score S := he (show size (s • W) = 1 from hw)
  rw [u.scale_score] at h1
  rw [scale_size] at hw
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  rwa [mul_left_comm,hw,mul_one]

theorem optimal_iff {u : Price} {c : ℝ} {T : Grid A} :
    Optimal u c T ↔ G (wide T) - localG T = u.quota c T := by
  unfold Optimal Price.score gain Price.quota
  constructor <;> intro h <;> linarith

theorem Upper.limit {u : Price} {c : ℝ} (h : Upper u c A) (T : Grid A) :
    G (wide T) - localG T ≤ u.quota c T := by
  have he := h T
  unfold Price.score gain at he
  unfold Price.quota
  linarith

theorem Optimal.scale {u : Price} {c : ℝ} {T : Grid A} (h : Optimal u c T) (r : ℝ) :
    Optimal u c (r • T) := by
  rw [Optimal,scale_size,Price.scale_score,show u.score T = _ from h]
  ring

end StrongAdditivity.Binary
