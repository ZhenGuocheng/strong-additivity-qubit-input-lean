import StrongAdditivity.SixReduction

/-! # Entrywise domination of the complement of a three-row Gram matrix -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]

def Dominates (Y X : CMatrix A) := ∀ i j, ‖X i j‖ ≤ (Y i j).re ∧ (Y i j).im = 0

omit [DecidableEq A] in
theorem Dominates.mul {X Y U V : CMatrix A} (h : Dominates Y X) (g : Dominates V U) :
    Dominates (Y * V) (X * U) := by
  intro i j
  simp only [Matrix.mul_apply, Complex.re_sum, Complex.im_sum]
  constructor
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, Complex.mul_re, (h i k).2, zero_mul, sub_zero]
    exact mul_le_mul (h i k).1 (g k j).1 (norm_nonneg _) ((norm_nonneg _).trans (h i k).1)
  · exact Finset.sum_eq_zero fun k _ => by simp [Complex.mul_im, (h i k).2, (g k j).2]

theorem Dominates.pow {X Y : CMatrix A} (h : Dominates Y X) (n : ℕ) :
    Dominates (Y ^ n) (X ^ n) := by
  induction n with
  | zero =>
    intro i j
    by_cases hij : i = j <;> simp [hij]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

omit [DecidableEq A] in
theorem Dominates.trace {X Y : CMatrix A} (h : Dominates Y X) :
    X.trace.re ≤ Y.trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  exact Finset.sum_le_sum fun i _ => (Complex.re_le_norm _).trans (h i i).1

theorem diag_real (ρ : State A) (i : A) : ρ.matrix i i = (diagProb ρ i : ℂ) :=
  (Complex.conj_eq_iff_re.mp (ρ.pos.isHermitian.apply i i)).symm

theorem complement_entry (ρ : State A) (i : A) :
    ‖(1 - ρ.matrix) i i‖ = 1 - diagProb ρ i ∧ ((1 - ρ.matrix) i i).im = 0 := by
  rw [Matrix.sub_apply, Matrix.one_apply_eq, diag_real]
  simp [← Complex.ofReal_one, ← Complex.ofReal_sub, abs_of_nonneg (sub_nonneg.mpr
    ((diagProb ρ).le_one i))]

def signedPartner (x : PureVector Slot) := signedRoot (diagProb x.state)

def triangleState (x : PureVector Slot) := (liftKet sixIso x).state.marginalA

theorem signed_amplitude (x : PureVector Slot) (s : Slot) :
    (liftKet sixIso (signedPartner x)).amp (position s) =
      orientation s.2 * (‖x.amp s‖ : ℂ) := by
  rw [six_lift, signedPartner, signedRoot_amp, diag_ket, Complex.normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

theorem triangle_diag (x : PureVector Slot) (i : Tri) :
    (triangleState (signedPartner x)).matrix i i = (triangleState x).matrix i i := by
  simp only [triangleState, State.marginalA_matrix, partialTraceB, PureVector.state_matrix_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j
    rw [six_zero, six_zero]
  obtain ⟨s, hs⟩ := position_covers i j h
  rw [← hs, six_lift, six_lift]
  rw [show ∀ z : ℂ, z * star z = (Complex.normSq z : ℂ) from Complex.mul_conj,
    show ∀ z : ℂ, z * star z = (Complex.normSq z : ℂ) from Complex.mul_conj,
    ← diag_ket, ← diag_ket, signedPartner, signedRoot_diag]

theorem triangle_product (x : PureVector Slot) {i j : Tri} (h : i ≠ j) (k : Tri) :
    (liftKet sixIso (signedPartner x)).amp (i,k) * star ((liftKet sixIso (signedPartner x)).amp (j,k)) =
      -(‖(liftKet sixIso x).amp (i,k) * star ((liftKet sixIso x).amp (j,k))‖ : ℂ) := by
  by_cases hi : i = k
  · subst k
    simp [six_zero]
  by_cases hj : j = k
  · subst k
    simp [six_zero]
  obtain ⟨s, hs⟩ := position_covers i k hi
  obtain ⟨t, ht⟩ := position_covers j k hj
  have hst : s ≠ t := by
    rintro rfl
    exact h (Prod.mk.inj (hs.symm.trans ht)).1
  have hb := column_sign s t hst (by rw [hs, ht])
  rw [← hs, ← ht, signed_amplitude, signed_amplitude, six_lift, six_lift, norm_mul, norm_star]
  cases hs' : s.2 <;> cases ht' : t.2 <;> simp [orientation, hs', ht'] at hb ⊢

theorem triangle_comparison (x : PureVector Slot) :
    Dominates (1 - (triangleState (signedPartner x)).matrix) (1 - (triangleState x).matrix) := by
  intro i j
  by_cases h : i = j
  · subst j
    have he : (1 - (triangleState (signedPartner x)).matrix) i i =
        (1 - (triangleState x).matrix) i i := by
      simp only [Matrix.sub_apply, triangle_diag]
    rw [he, (complement_entry _ _).1]
    refine ⟨?_, (complement_entry _ _).2⟩
    rw [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re]
    exact le_rfl
  rw [Matrix.sub_apply, Matrix.one_apply_ne h, zero_sub, norm_neg,
    Matrix.sub_apply, Matrix.one_apply_ne h, zero_sub]
  simp only [triangleState, State.marginalA_matrix, partialTraceB, PureVector.state_matrix_apply,
    triangle_product x h, Finset.sum_neg_distrib, neg_neg, ← Complex.ofReal_sum]
  exact ⟨norm_sum_le _ _, rfl⟩

end StrongAdditivity
