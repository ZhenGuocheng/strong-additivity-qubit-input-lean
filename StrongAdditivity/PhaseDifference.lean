import StrongAdditivity.PhaseStability
import StrongAdditivity.PhaseMoments
import StrongAdditivity.LogShift

/-! # The phase difference quotient and the logarithmic defect -/

noncomputable section
namespace StrongAdditivity.Imaginary
open QIT Matrix
open Frequency Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {X Y : CMatrix A} {U : BasisU A} {V : BasisU B} {s t r : ℝ}

variable {L : Matrix C A ℂ} (M N : Matrix A B ℂ)

def comm (L : Matrix C A ℂ) (M : Matrix A B ℂ) := gamma (L*M) - L * gamma M

theorem velocity_comm (L : Matrix C A ℂ) :
    velocity ((L*M)*(L*M)ᴴ) (Mᴴ*M) (L*M) = -comm L M := by
  rw [velocity,comm,gamma,gamma,neg_sub,gram_intertwines M,Matrix.mul_assoc]

theorem step_comm (hl : Lᴴ*L ≤ 1) (t : ℝ) :
    HS (path L M t - L*M + (Complex.I * (t:ℂ)) • comm L M) ≤
      64*t^2 * HS M := by
  have hr : (L*M)ᴴ*(L*M) ≤ Mᴴ*M := by
    have h := conj_mono hl M
    rw [conjTranspose_mul]
    simpa only [Matrix.mul_assoc,Matrix.one_mul] using h
  have he := total_error (le_refl ((L*M)*(L*M)ᴴ)) hr t
  rw [error,velocity_comm,smul_neg,sub_neg_eq_add,Matrix.trace_mul_comm Mᴴ M] at he
  have hu : HS (L*M)^2 ≤ HS M^2 :=
    pow_le_pow_left₀ (HS_nonneg _) (contraction M hl) 2
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (HS_nonneg _))
  unfold path
  rw [← show HS (L*M)^2 = ((L*M)*(L*M)ᴴ).trace.re from HS_sq _,
    ← show HS M^2 = (M*Mᴴ).trace.re from HS_sq _] at he
  linarith only [he,mul_le_mul_of_nonneg_left hu (show 0 ≤ 1024*t^4 by positivity),
    mul_nonneg (show 0 ≤ t^4 by positivity) (sq_nonneg (HS M))]

theorem quotient_bound (hl : Lᴴ*L ≤ 1) (ht : 0 < t) (ht' : t ≤ 1) :
    t * HS (comm L M - comm L N) ≤
      64*t^2 * HS M + 64*t^2 * HS N + 10 * HS (M-N) := by
  let c := Complex.I * (t:ℂ)
  have hc : ‖c‖ = t := by simp [c,abs_of_pos ht]
  have he : c • (comm L M - comm L N) =
      ((path L M t - L*M + c • comm L M) - (path L N t - L*N + c • comm L N)) -
      ((path L M t - path L N t) - L*(M-N)) := by
    rw [smul_sub,Matrix.mul_sub]
    abel
  conv_lhs => rw [← hc,← HS_smul_complex,he]
  refine (HS_sub _ _).trans (add_le_add ((HS_sub _ _).trans
    (add_le_add (step_comm M hl t) (step_comm N hl t))) ?_)
  refine (HS_sub _ _).trans ((add_le_add
    (path_lipschitz M N hl (by rwa [abs_of_pos ht])) (contraction (M-N) hl)).trans ?_)
  exact le_of_eq (by ring)

end StrongAdditivity.Imaginary
