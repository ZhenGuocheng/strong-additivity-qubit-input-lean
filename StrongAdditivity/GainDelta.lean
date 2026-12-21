import StrongAdditivity.GainMap

/-! # Subtraction of the weighted single-block contributions -/

noncomputable section
namespace StrongAdditivity.GainMap
open QIT Matrix MeasureTheory

variable {I D F : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype F] (S : GainMap I)

def delta (X : ℝ) (x : I → ℝ) := X - ∑ i, S.q i * x i

omit [Fintype I] in
theorem weight_nonneg (i : I) : 0 ≤ S.q i :=
  (S.orthogonal.weight i) ▸ hsSq_nonneg _

theorem delta_add (X Y : ℝ) (x y : I → ℝ) :
    S.delta (X+Y) (fun i => x i + y i) = S.delta X x + S.delta Y y := by
  simp only [delta,mul_add,Finset.sum_add_distrib]
  ring

theorem delta_sub (X Y : ℝ) (x y : I → ℝ) :
    S.delta (X-Y) (fun i => x i - y i) = S.delta X x - S.delta Y y := by
  simp only [delta,mul_sub,Finset.sum_sub_distrib]
  ring

theorem delta_mul (X c : ℝ) (x : I → ℝ) :
    S.delta (c * X) (fun i => c * x i) = c * S.delta X x := by
  simp only [delta,mul_sub,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem delta_mass (Y : I → Matrix D F ℂ) :
    S.delta (hsSq (combine S.K Y)) (fun i => hsSq (Y i)) = 0 := by
  simp only [delta,← HS_sq,S.orthogonal.HS_sq_combine,sub_self]

theorem delta_ip (Y Z : I → Matrix D F ℂ) (W : Matrix (S.B × D) (S.E × F) ℂ) :
    S.delta (ip (combine S.K Y) W) (fun i => ip (Y i) (Z i)) =
      ip (combine S.K Y) (W - combine S.K Z) := by
  rw [ip_sub,S.orthogonal.ip_combine,delta]

theorem combined_mass_le (Y : I → Matrix D F ℂ) : hsSq (combine S.K Y) ≤ tupleMass Y := by
  rw [← HS_sq,S.orthogonal.HS_sq_combine,tupleMass_eq]
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (S.bounded i)

theorem delta_bound (Y : I → Matrix D F ℂ) {X c : ℝ} {x : I → ℝ} (hc : 0 ≤ c)
    (hX : |X| ≤ c * hsSq (combine S.K Y)) (hx : ∀ i, |x i| ≤ c * hsSq (Y i)) :
    |S.delta X x| ≤ 2 * c * tupleMass Y := by
  have h₁ : |∑ i, S.q i * x i| ≤ c * hsSq (combine S.K Y) := by
    have hm := sub_eq_zero.mp (S.delta_mass Y)
    rw [hm, Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul,abs_of_nonneg (S.weight_nonneg i),mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (hx i) (S.weight_nonneg i)
  apply (abs_sub _ _).trans
  linarith [mul_le_mul_of_nonneg_left (S.combined_mass_le Y) hc]

theorem delta_continuous {X : ℝ → ℝ} {x : I → ℝ → ℝ} (h : Continuous X)
    (h' : ∀ i, Continuous (x i)) : Continuous (fun t => S.delta (X t) (fun i => x i t)) :=
  h.sub (continuous_finsetSum _ fun i _ => continuous_const.mul (h' i))

theorem delta_integral {X : ℝ → ℝ} {x : I → ℝ → ℝ} (h : Continuous X)
    (h' : ∀ i, Continuous (x i)) (a b : ℝ) :
    (∫ t in a..b, S.delta (X t) (fun i => x i t)) =
      S.delta (∫ t in a..b, X t) (fun i => ∫ t in a..b, x i t) := by
  unfold delta
  have hc (i : I) : Continuous fun t => S.q i * x i t := continuous_const.mul (h' i)
  rw [intervalIntegral.integral_sub (h.intervalIntegrable _ _)
    ((continuous_finsetSum _ fun i _ => hc i).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (fun i _ => (hc i).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul]

end StrongAdditivity.GainMap
