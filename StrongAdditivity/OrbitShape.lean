import StrongAdditivity.SkewOrbit
import StrongAdditivity.PhaseDeterminant

/-! # The skew phase orbit stays positive and has constant diagonal -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {A B H X Y D Z : RMat} {U : OBasis} {d : Fin 3 → ℝ}

theorem orbit_herm (hx : Aᵀ = A) (hz : Zᵀ = -Z) (t : ℝ) :
    (orbit A Z t).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  rw [Matrix.conjTranspose_apply]
  have ha : A j i = A i j := congrArg (fun M : RMat => M i j) hx
  have he : Z j i = -Z i j := congrArg (fun M : RMat => M i j) hz
  simp [orbit,rotateAmp,ha,he,neg_div,← Complex.exp_conj]

theorem orbit_off (hx : Aᵀ = A) (ha : NegativeOff A) (hz : Zᵀ = -Z) (t : ℝ) :
    OffDiagonal (toC A) (orbit A Z t) := by
  refine ⟨toC_herm hx,orbit_herm hx hz t,?_,?_⟩
  · intro i
    simp [orbit,rotateAmp,skew_trace hz]
  · intro i j hij
    have hn : ‖rotateAmp (A i j) (Z i j / A i j) t‖ = ‖(A i j : ℂ)‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm,
        rotate_norm]
    simp only [toC_apply,orbit,Matrix.of_apply,hn,Complex.norm_real,Real.norm_eq_abs,
      abs_of_neg (ha i j hij),Complex.ofReal_neg,neg_neg]

theorem velocity_herm (hz : Zᵀ = -Z) : (Complex.I • toC Z).IsHermitian := by
  rw [Matrix.IsHermitian,Matrix.conjTranspose_smul,← toC_transpose,hz]
  ext i j
  simp

theorem acceleration_trace (A : RMat) (hz : Zᵀ = -Z) : (acceleration A Z).trace = 0 := by
  simp [acceleration,Matrix.trace,skew_trace hz]

theorem orbit_entropy (h : (toC A).PosDef) (hx : Aᵀ = A)
    (ha : NegativeOff A) (hz : Zᵀ = -Z) (t : ℝ) :
    HasDerivAt (fun s => g (orbit A Z s))
      (gVelocity (orbit A Z t) (orbitSpeed A Z t)) t :=
  deriv_g (orbit_deriv A Z t) ((orbit_off hx ha hz t).positive h)
    (Eventually.of_forall fun s => orbit_herm hx hz s)

end Six

end StrongAdditivity
