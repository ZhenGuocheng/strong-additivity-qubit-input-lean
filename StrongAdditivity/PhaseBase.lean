import StrongAdditivity.EntropyProduct
import StrongAdditivity.PhaseGram

/-! # The loss of the original objective under one phase variation -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Filter Topology
open scoped Kronecker MatrixOrder ComplexOrder

variable {A B D F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
theorem G_mean (V W : Matrix D F ℂ) (t : ℝ) :
    g (V*Vᴴ + t^2 • (W * Wᴴ)) ≤ (G (V+t • W) + G (V+(-t) • W))/2 := by
  have hl : 0 ≤ (V+t • W) * (V+t • W)ᴴ := (posSemidef_self_mul_conjTranspose _).nonneg
  have hr : 0 ≤ (V+(-t) • W) * (V+(-t) • W)ᴴ := (posSemidef_self_mul_conjTranspose _).nonneg
  have he : V*Vᴴ + t^2 • (W * Wᴴ) = (1/2:ℝ) • ((V+t • W) * (V+t • W)ᴴ) +
      (1/2:ℝ) • ((V+(-t) • W) * (V+(-t) • W)ᴴ) := by
    rw [gram_step,gram_step,parabola,parabola,neg_smul,neg_sq,← smul_add]
    have eq (R S T : CMatrix D) : (R+S+T) + (R+-S+T) = (2:ℝ) • (R+T) := by rw [two_smul]; abel
    rw [eq,smul_smul]
    norm_num
  have h := g_convex hl hr (by norm_num) (by norm_num) (by norm_num) he
  unfold G
  linarith

omit [DecidableEq B] [DecidableEq F] in
theorem G_full_lower {M : Matrix A B ℂ} {Y : Matrix D F ℂ} {a : ℝ}
    {V : Matrix (A × D) (B × F) ℂ} (W : Matrix D F ℂ)
    (hy : (Y*Yᴴ).PosDef) (ha : 0 < a)
    (hl : (M*Mᴴ) ⊗ₖ (a • (Y*Yᴴ)) ≤ V*Vᴴ) :
    LowerCurve (fun t : ℝ => G (V + t • (M ⊗ₖ W)))
      (G M * (W*Wᴴ).trace.re + (M*Mᴴ).trace.re * gVelocity (a • (Y*Yᴴ)) (W*Wᴴ)) := by
  have h := g_supported_lower (posSemidef_self_mul_conjTranspose M).nonneg hy
    (posSemidef_self_mul_conjTranspose W).nonneg ha hl
  apply h.compare
  refine Eventually.of_forall fun t => ?_
  have hu := G_mean V (M ⊗ₖ W) t
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul] at hu
  simp only [neg_sq,zero_pow (by decide : 2 ≠ 0),zero_smul,add_zero]
  change _ ≤ _ + _ - 2*g (V*Vᴴ)
  linarith

omit [DecidableEq B] [DecidableEq F] in
theorem phase_base {M : Matrix A B ℂ} {Y : Matrix D F ℂ} {a : ℝ}
    {V : Matrix (A × D) (B × F) ℂ} {P : CMatrix F} (hp : P.IsHermitian)
    (hm : hsSq M = 1) (hy : (Y*Yᴴ).PosDef) (ha : 0 < a)
    (hl : (M*Mᴴ) ⊗ₖ (a • (Y*Yᴴ)) ≤ V*Vᴴ) :
    LowerCurve (fun t : ℝ => G (V + t • (M ⊗ₖ phaseDir Y P)) - G (Y + t • phaseDir Y P))
      ((G M + Real.log a) * (P * (Yᴴ*Y) * P).trace.re) := by
  let W := phaseDir Y P
  have h₁ := G_full_lower W hy ha hl
  have h₂ := (quadratic_g_flat hy (posSemidef_self_mul_conjTranspose W).nonneg).neg.lower
  have h := h₁.add h₂
  have he (t : ℝ) : g (Y*Yᴴ + t^2 • (W * Wᴴ)) = G (Y + t • W) := (congrArg g (phase_left Y hp t)).symm
  change (M*Mᴴ).trace.re = 1 at hm
  simp_rw [he, hm, gVelocity_scale hy ha, one_mul, ← sub_eq_add_neg] at h
  have eq : G M * (W*Wᴴ).trace.re +
      (Real.log a * (W*Wᴴ).trace.re + gVelocity (Y*Yᴴ) (W*Wᴴ)) -
      gVelocity (Y*Yᴴ) (W*Wᴴ) = (G M + Real.log a) * (P * (Yᴴ*Y) * P).trace.re := by
    rw [← phase_trace Y hp]
    unfold W
    ring
  rwa [eq] at h

end StrongAdditivity
