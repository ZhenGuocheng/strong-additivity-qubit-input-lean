import StrongAdditivity.LabelLifts

/-! # Lifting matched isometries across a supported block map -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {I B E A : Type} [Fintype A] [DecidableEq A]
    {K : I → Matrix B E ℂ} {N W : I → CMatrix A} {m n : Matching I}

theorem RowSupport.isometries (h : RowSupport m K) (hn : ∀ i, N (m.mate i) = N i)
    (hu : ∀ i, (N i)ᴴ * N i = 1) :
    ∃ M : B → CMatrix A, Respects K N M ∧ ∀ b, (M b)ᴴ * M b = 1 := by
  classical
  have he (b : B) : ∃ M : CMatrix A, Mᴴ * M = 1 ∧ ∀ i e, K i b e ≠ 0 → M = N i := by
    by_cases hh : ∃ i e, K i b e ≠ 0
    · obtain ⟨i,e,hi⟩ := hh
      refine ⟨N i,hu i,?_⟩
      intro j f hj
      rcases h i j b e f hi hj with rfl|rfl
      · rfl
      · exact (hn i).symm
    exact ⟨1,by simp,fun i e hi => False.elim (hh ⟨i,e,hi⟩)⟩
  choose M hm hr using he
  exact ⟨M,fun i b e => hr b i e,hm⟩

variable [Fintype B] [DecidableEq B]

theorem labelOp_isometry {M : B → CMatrix A} (hu : ∀ b, (M b)ᴴ * M b = 1) :
    (labelOp M)ᴴ * labelOp M = 1 := by
  rw [labelOp_adj,labelOp_mul]
  simp_rw [hu]
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j <;> simp [h,labelOp,Matrix.one_apply]

variable [Fintype I] [Fintype E] [DecidableEq E]

theorem RowSupport.G_action (h : RowSupport m K) (hn : ∀ i, N (m.mate i) = N i)
    (hu : ∀ i, (N i)ᴴ * N i = 1) (Y : I → CMatrix A) :
    G (combine K (act N Y)) = G (combine K Y) := by
  obtain ⟨M,hr,hm⟩ := h.isometries hn hu
  rw [hr.combine_act,G_left _ _ (labelOp_isometry hm)]

theorem G_rev_action (h : RowSupport n (adjBlocks K)) (hw : ∀ i, W (n.mate i) = W i)
    (hu : ∀ i, (W i)ᴴ * W i = 1) (Y : I → CMatrix A) :
    G (combine K (revAct W Y)) = G (combine K Y) := by
  rw [← G_adj,← combine_adj,adj_revAct,h.G_action hw hu,combine_adj,G_adj]

end StrongAdditivity
