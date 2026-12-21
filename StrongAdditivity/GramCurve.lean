import StrongAdditivity.HessianEstimate
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Regularized Gram matrices and their first two variations -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def regGram (ε : ℝ) (X : Matrix A B ℂ) : CMatrix A := X * Xᴴ + ε • (1 : CMatrix A)

omit [DecidableEq B] in
theorem regGram_positive {ε : ℝ} (hε : 0 < ε) (X : Matrix A B ℂ) : (regGram ε X).PosDef :=
  Matrix.PosDef.posSemidef_add (Matrix.posSemidef_self_mul_conjTranspose X)
    (Matrix.PosDef.one.smul hε)

theorem deriv_cross {X Y : ℝ → Matrix A B ℂ} {G H : Matrix A B ℂ} {t : ℝ}
    (hX : HasDerivAt X G t) (hY : HasDerivAt Y H t) :
    HasDerivAt (fun s => X s * (Y s)ᴴ) (G * (Y t)ᴴ + X t * Hᴴ) t := by
  apply matrixDeriv_iff.mpr
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
    ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum
    (A := fun k s => X s i k * star (Y s j k))
    (fun k _ => (matrixDeriv_iff.mp hX i k).mul (matrixDeriv_iff.mp hY j k).star)

theorem deriv_gram {X : ℝ → Matrix A B ℂ} {G : Matrix A B ℂ} {t : ℝ}
    (hX : HasDerivAt X G t) (ε : ℝ) :
    HasDerivAt (fun s => regGram ε (X s)) (realPart (G * (X t)ᴴ)) t := by
  rw [realPart, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  exact (deriv_cross hX hX).add_const _

def gramAccel (X G H : Matrix A B ℂ) : CMatrix A :=
  (H * Xᴴ + G * Gᴴ) + (G * Gᴴ + X * Hᴴ)

theorem deriv_gram_speed {X G : ℝ → Matrix A B ℂ} {H : Matrix A B ℂ} {t : ℝ}
    (hX : HasDerivAt X (G t) t) (hG : HasDerivAt G H t) :
    HasDerivAt (fun s => realPart (G s * (X s)ᴴ)) (gramAccel (X t) (G t) H) t := by
  simp only [realPart, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  exact (deriv_cross hG hX).add (deriv_cross hX hG)

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem gramAccel_imag (X G H : Matrix A B ℂ) :
    gramAccel X (Complex.I • G) H = gramAccel X G H := by
  simp only [gramAccel, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

def regG (ε : ℝ) (X : Matrix A B ℂ) := g (regGram ε X)

def regSpeed (ε : ℝ) (X G : Matrix A B ℂ) :=
  gVelocity (regGram ε X) (realPart (G * Xᴴ))

theorem deriv_regG {ε : ℝ} (hε : 0 < ε) {X : ℝ → Matrix A B ℂ} {G : Matrix A B ℂ} {t : ℝ}
    (hX : HasDerivAt X G t) :
    HasDerivAt (fun s => regG ε (X s)) (regSpeed ε (X t) G) t :=
  deriv_g (deriv_gram hX ε) (regGram_positive hε _)
    (Eventually.of_forall fun _ => (regGram_positive hε _).isHermitian)

theorem deriv_regSpeed {ε : ℝ} (hε : 0 < ε) {X G : ℝ → Matrix A B ℂ}
    {H : Matrix A B ℂ} {t : ℝ} (hX : HasDerivAt X (G t) t) (hG : HasDerivAt G H t)
    {U : BasisU A} {d : A → ℝ} (hs : inFrame U (regGram ε (X t)) = realDiag d)
    (hd : ∀ i, 0 < d i) :
    HasDerivAt (fun s => regSpeed ε (X s) (G s))
      (gHessian U d (realPart (G t * (X t)ᴴ)) +
       gVelocity (regGram ε (X t)) (gramAccel (X t) (G t) H)) t := by
  have hh : (realPart (G t * (X t)ᴴ)).IsHermitian := by
    simp [Matrix.IsHermitian, realPart, add_comm]
  exact deriv_g_velocity (deriv_gram hX ε) (deriv_gram_speed hX hG) (regGram_positive hε _)
    (Eventually.of_forall fun _ => (regGram_positive hε _).isHermitian) hh hs hd

end StrongAdditivity
