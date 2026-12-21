import StrongAdditivity.ScaleScore

/-! # Bounds for sums of gain functionals -/

noncomputable section
namespace StrongAdditivity.Regulation
open Matrix QIT

variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] (u : Regulation I) {K : I → Matrix B E ℂ}
    (hk : OrthogonalMap K (fun _ => 1)) (N : ℕ) (f g : GainMap I → ℝ)

theorem sumGain_add :
    u.sumGain hk N (fun S => f S + g S) = u.sumGain hk N f + u.sumGain hk N g := by
  simp only [sumGain,mul_add,Finset.sum_add_distrib]

theorem sumGain_sub :
    u.sumGain hk N (fun S => f S - g S) = u.sumGain hk N f - u.sumGain hk N g := by
  simp only [sumGain,mul_sub,Finset.sum_sub_distrib]

theorem sumGain_mul (r : ℝ) :
    u.sumGain hk N (fun S => r * f S) = r * u.sumGain hk N f := by
  simp only [sumGain,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sumGain_le (h : ∀ s ∈ labels I N, f (u.component hk s) ≤ g (u.component hk s)) :
    u.sumGain hk N f ≤ u.sumGain hk N g :=
  Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (h s hs) (u.weight_pos s).le

theorem sumGain_abs : |u.sumGain hk N f| ≤ u.sumGain hk N (fun S => |f S|) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans_eq
  exact Finset.sum_congr rfl fun s _ => by rw [abs_mul,abs_of_pos (u.weight_pos s)]

theorem sumGain_bound {L : ℝ} (hl : 0 ≤ L)
    (hf : ∀ s ∈ labels I N, f (u.component hk s) ≤ L) :
    u.sumGain hk N f ≤ u.weightBound * (u.q^N)⁻¹ * L := by
  apply (u.sumGain_le hk N f (fun _ => L) hf).trans
  rw [sumGain, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (u.total_weight_le N) hl

theorem subterm_le (s : Label I) (hs : s ∈ labels I N)
    (hf : ∀ t ∈ labels I N, 0 ≤ f (u.component hk t)) :
    u.coeffWeight s * f (u.component hk s) ≤ u.sumGain hk N f :=
  Finset.single_le_sum (fun t ht => mul_nonneg (u.weight_pos t).le (hf t ht)) hs

def variationFactor (I B : Type) [Fintype I] [Fintype B] :=
  holderFactor I B + holderFactor I Unit + holderFactor I Bool

omit [DecidableEq I] [DecidableEq B] in
theorem variationFactor_nonneg (I B : Type) [Fintype I] [Fintype B] : 0 ≤ variationFactor I B :=
  add_nonneg (add_nonneg (holderFactor_nonneg _ _) (holderFactor_nonneg _ _)) (holderFactor_nonneg _ _)

theorem component_factor (s : Label I) :
    (u.component hk s).factor ≤ variationFactor I B := by
  have hb := holderFactor_nonneg I B
  have hu := holderFactor_nonneg I Unit
  have hf := holderFactor_nonneg I Bool
  unfold variationFactor
  rcases s with _|⟨(_|_),k,i⟩
  · change holderFactor I B ≤ _
    linarith
  · change holderFactor I Bool ≤ _
    linarith
  · change holderFactor I Unit ≤ _
    linarith

end StrongAdditivity.Regulation
