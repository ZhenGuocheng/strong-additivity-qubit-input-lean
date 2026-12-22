import StrongAdditivity.QutritMarginals
import StrongAdditivity.MainResults
import StrongAdditivity.WitnessResults

/-! # Independence of the two rank conditions with full local supports -/

noncomputable section
namespace StrongAdditivity.Qutrit
open QIT Matrix
open scoped ComplexOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A] [DecidableEq A]

theorem column_in_space (V : ReferenceIsometry I A) (i : I) :
    (columnKet V i).amp ∈ supp (frameState V) := by
  rw [← frame_ensemble]
  exact (equalLaw I).ket_mem_mix _ (equalLaw_positive i)

omit [Nonempty I] in
theorem column_nonzero (V : ReferenceIsometry I A) (i : I) : (columnKet V i).amp ≠ 0 := by
  intro hz
  have h := ket_norm (columnKet V i)
  simp [hz] at h

theorem first_full_vector : schmidtRank (columnKet first 0).amp = 3 := by
  rw [schmidtRank,column_matrix,first_columns,Matrix.rank_of_isUnit _ first_invertible,
    Fintype.card_fin]

theorem first_local :
    supp (frameState first).marginalA = ⊤ ∧ supp (frameState first).marginalB = ⊤ := by
  rw [← frame_ensemble,Law.mix_marginalA,Law.mix_marginalB]
  constructor
  · apply full_support_of_rank
    have hl := (equalLaw (Fin 2)).supp_le_mix
      (fun i => (columnKet first i).state.marginalA) (equalLaw_positive 0)
    refine le_trans ?_ (rank_mono hl)
    rw [rank_left,first_full_vector,Fintype.card_fin]
  · apply full_support_of_rank
    have hr := (equalLaw (Fin 2)).supp_le_mix
      (fun i => (columnKet first i).state.marginalB) (equalLaw_positive 0)
    refine le_trans ?_ (rank_mono hr)
    rw [rank_right,first_full_vector,Fintype.card_fin]

theorem mixture_full (d : Tri → Tri → ℝ)
    (x : Tri → State Tri) (he : ∀ i, (x i).matrix = realDiag (d i))
    (hp : ∀ j, 0 < d 0 j + d 1 j + d 2 j) :
    supp ((equalLaw Tri).mix x) = ⊤ := by
  have hh : ((equalLaw Tri).mix x).matrix =
      realDiag (fun j => (d 0 j + d 1 j + d 2 j) / 3) := by
    rw [Law.mix_matrix]
    ext i j
    by_cases hij : i = j
    · subst j
      norm_num [Matrix.sum_apply,he,realDiag,Tri,Fin.sum_univ_succ,Complex.real_smul]
      ring
    · simp [Matrix.sum_apply,he,realDiag,hij]
  apply full_support_of_rank
  rw [hh,Matrix.rank_of_det_ne_zero]
  rw [realDiag,Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    Complex.ofReal_ne_zero.mpr (div_pos (hp i) (by norm_num)).ne'

theorem second_local :
    supp (frameState second).marginalA = ⊤ ∧ supp (frameState second).marginalB = ⊤ := by
  rw [← frame_ensemble,Law.mix_marginalA,Law.mix_marginalB]
  constructor
  · apply mixture_full leftSecond _ second_left
    intro i
    fin_cases i <;> norm_num [leftSecond]
  · apply mixture_full rightSecond _ second_right
    intro i
    fin_cases i <;> norm_num [rightSecond]

/-- Exact support dimension and exact largest Schmidt rank. -/
def rankPair (ρ : State (Tri × Tri)) (r u : ℕ) : Prop :=
  ρ.matrix.rank = r ∧ UpperRankLE (supp ρ) u ∧
    ∃ v ∈ supp ρ, schmidtRank v = u

theorem first_pair : rankPair (frameState first) 2 3 := by
  refine ⟨frame_rank first,?_,_,column_in_space first 0,first_full_vector⟩
  rw [frame_support]
  exact first_upper

theorem second_constant (v : Tri × Tri → ℂ) (hv : v ∈ supp (frameState second)) (hn : v ≠ 0) :
    schmidtRank v = 2 :=
  constant_rank v (by rwa [frame_support] at hv) hn

theorem second_pair : rankPair (frameState second) 3 2 := by
  have h := column_in_space second 0
  refine ⟨frame_rank second,?_,_,h,second_constant _ h (column_nonzero _ _)⟩
  rw [frame_support]
  exact second_upper

theorem second_no_cross : ¬ RankSpace.Cross (supportMatrix (supp (frameState second))) :=
  excludes_cross _ second_pair.1 second_constant

theorem independence :
    ((frameState first).matrix.rank ≤ 2 ∧ ¬ UpperRankLE (supp (frameState first)) 2) ∧
    (¬ (frameState second).matrix.rank ≤ 2 ∧ UpperRankLE (supp (frameState second)) 2) := by
  obtain ⟨ha,_,v,hv,h3⟩ := first_pair
  refine ⟨⟨ha.le,fun h => ?_⟩,⟨?_,second_pair.2.1⟩⟩
  · have := h v hv
    omega
  · rw [second_pair.1]
    decide

theorem first_strong : StrongAt (frameState first) :=
  strong_at _ (Or.inl independence.1.1)

theorem second_strong : StrongAt (frameState second) :=
  strong_at _ (Or.inr independence.2.2)

theorem first_channel : StrongChannel first.outputChannel :=
  eligible_channel _ (Or.inl (Fintype.card_fin 2).le)

theorem second_channel : StrongChannel second.outputChannel :=
  eligible_channel _ (Or.inr ((upperRank_image_top_iff second 2).mp second_upper))

end StrongAdditivity.Qutrit
