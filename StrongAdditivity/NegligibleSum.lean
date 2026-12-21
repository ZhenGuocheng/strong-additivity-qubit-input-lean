import StrongAdditivity.WeightedErrors

/-! # Uniformity over a changing finite set of components -/

noncomputable section
namespace StrongAdditivity.Regulation
open Matrix QIT Filter Topology

variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {K : I → Matrix B E ℂ} (u : Regulation I)
    (hk : OrthogonalMap K (fun _ => 1))

theorem negligible_sum {s : DecayScale} (k : ℕ → ℕ) (F : ℕ → GainMap I → ℝ)
    (h : ∀ l : ℕ → Label I,
      s.Negligible (fun j => u.q^(k j)) (fun j => F j (u.component hk (l j)))) :
    s.Fast (fun j => u.sumGain hk (k j) (F j)) := by
  classical
  have h₀ (j : ℕ) : (labels I (k j)).Nonempty := ⟨none,by simp [labels]⟩
  choose l hl hmax using fun j =>
    Finset.exists_max_image (labels I (k j)) (fun x => |F j (u.component hk x)|) (h₀ j)
  have he := h l
  unfold DecayScale.Negligible at he
  apply ((DecayScale.Moderate.const s u.weightBound).mul_fast he.abs).of_bound
  refine Eventually.of_forall fun j => ?_
  apply (u.sumGain_abs hk (k j) (F j)).trans
  rw [abs_div,abs_of_pos (pow_pos u.q_pos _),div_eq_inv_mul,← mul_assoc]
  exact u.sumGain_bound hk _ _ (abs_nonneg _) (hmax j)

theorem negligible_difference {s : DecayScale} (k : ℕ → ℕ) (F G : ℕ → GainMap I → ℝ)
    (h : ∀ l : ℕ → Label I,
      s.Negligible (fun j => u.q^(k j)) (fun j =>
        F j (u.component hk (l j)) - G j (u.component hk (l j)))) :
    s.Fast (fun j => u.sumGain hk (k j) (F j) - u.sumGain hk (k j) (G j)) := by
  simpa only [sumGain_sub] using u.negligible_sum hk k (fun j S => F j S - G j S) h

omit [Fintype I] in
theorem component_dims (l : Label I) :
    Fintype.card (u.component hk l).B ≤ Fintype.card B + 2 ∧
    Fintype.card (u.component hk l).E ≤ Fintype.card E + 2 := by
  rcases l with _|⟨(_|_),k,i⟩
  · exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  · change 2 ≤ _ ∧ 1 ≤ _
    omega
  · change 1 ≤ _ ∧ 2 ≤ _
    omega

end StrongAdditivity.Regulation
