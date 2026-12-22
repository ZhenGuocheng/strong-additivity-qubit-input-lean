import StrongAdditivity.ProbeGramPath
import StrongAdditivity.KernelRegularity
import StrongAdditivity.SpectralCut
import StrongAdditivity.CfcIntertwine

/-! # Spectral multipliers in the eigenbases at the two ends of a link -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation.Samples Set
open scoped Kronecker Matrix.Norms.L2Operator
variable {I A : Type} [Fintype A] [DecidableEq A]
    {Y N : I → CMatrix A} {i k : I} {r c L : ℝ}

def eigU (x : CMatrix A) : BasisU A :=
  (posSemidef_self_mul_conjTranspose x).isHermitian.eigenvectorUnitary

def eigD (x : CMatrix A) : A → ℝ :=
  (posSemidef_self_mul_conjTranspose x).isHermitian.eigenvalues

theorem eig_frame (x : CMatrix A) : inFrame (eigU x) (x*xᴴ) = realDiag (eigD x) :=
  hermitian_frame _

theorem eig_pos {x : CMatrix A} (h : IsUnit x) : ∀ a, 0 < eigD x a :=
  (gram_positive h).eigenvalues_pos

theorem eig_root {x : CMatrix A} (h : IsUnit x) :
    inFrame (eigU x) (leftRoot x) = realDiag (fun a => √(eigD x a)) := by
  have he := halfPower_diag (gram_positive h) 1
  simp only [halfPower_one (gram_positive h),Real.rpow_one] at he
  exact he

def logGap (x y : CMatrix A) (a b : A) := Real.log (eigD x a) - Real.log (eigD y b)

def linkV (m : LinkKind) (x y : CMatrix A) : CMatrix A :=
  match m with
  | .row => 1
  | .col => ((polar_form x).choose : CMatrix A) * ((polar_form y).choose : CMatrix A)ᴴ

def mixedKernel (x y V : CMatrix A) (f : ℝ → ℂ) :=
  (eigU x : CMatrix A) *
    Matrix.of (fun a b => f (logGap x y a b) * between (eigU x) (eigU y) V a b) *
    star (eigU y : CMatrix A)

theorem mult_entry (x y V : CMatrix A) (f : ℝ → ℂ) (a b : A) :
    between (eigU x) (eigU y) (mixedKernel x y V f) a b =
      f (logGap x y a b) * between (eigU x) (eigU y) V a b := by
  simp only [between,mixedKernel,← Matrix.mul_assoc,Unitary.coe_star_mul_self,one_mul]
  rw [Matrix.mul_assoc,Unitary.coe_star_mul_self,Matrix.mul_one]
  rfl

def testKernel (m : LinkKind) : ℝ → ℝ :=
  match m with
  | .row => shiftKernel
  | .col => Harmonic.psi

def derivativeBlock (m : LinkKind) (x y : CMatrix A) (c : ℝ) :=
  mixedKernel x y (linkV m x y) (fun d => ↑(testKernel m (c+d)))

def atLabel (i k : I) (b : Bool) := if b then k else i

def signedShift (b : Bool) (c : ℝ) := if b then -c else c

def scaledD (Y : I → CMatrix A) (i k : I) (c : ℝ) (b : Bool) (a : A) :=
  gain c b ^ 2 * eigD (Y (atLabel i k b)) a

theorem scaled_pos (h : ∀ i, IsUnit (Y i)) (i k : I) (c : ℝ) (b : Bool) (a : A) :
    0 < scaledD Y i k c b a := mul_pos (pow_pos (gain_pos _ _) 2) (eig_pos (h _) _)

theorem scaled_frame (Y : I → CMatrix A) (i k : I) (c : ℝ) (b : Bool) :
    inFrame (eigU (Y (atLabel i k b))) (baseGram Y i k c b) =
      realDiag (scaledD Y i k c b) := by
  unfold baseGram rowG atLabel
  rw [inFrame_smul,eig_frame,realDiag_smul]
  rfl

theorem scaled_gap (h : ∀ i, IsUnit (Y i)) (i k : I) (c : ℝ) (b : Bool) (a d : A) :
    Real.log (scaledD Y i k c b a) - Real.log (scaledD Y i k c (!b) d) =
      signedShift b c + logGap (Y (atLabel i k b)) (Y (atLabel i k (!b))) a d := by
  have hu := gain_pos c false
  have hv := gain_pos c true
  have hr := congrArg Real.log (gain_ratio c)
  rw [Real.log_div hu.ne' hv.ne',Real.log_exp] at hr
  have he (e : Bool) (j : A) : Real.log (scaledD Y i k c e j) =
      2 * Real.log (gain c e) + Real.log (eigD (Y (atLabel i k e)) j) := by
    rw [scaledD,Real.log_mul (pow_pos (gain_pos c e) 2).ne' (eig_pos (h _) j).ne',
      Real.log_pow,Nat.cast_ofNat]
  rw [he,he,logGap]
  cases b <;> simp only [signedShift,Bool.not_true,Bool.not_false,ite_true,Bool.false_eq_true,ite_false] <;>
    linarith

end StrongAdditivity.IntegralProbe
