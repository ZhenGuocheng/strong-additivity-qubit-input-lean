import StrongAdditivity.LogApproximation
import StrongAdditivity.SpectralDifference

/-! # Powers of the relative logarithm on a finite spectrum -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Matrix.Norms.L2Operator
variable {U : Type} [TopologicalSpace U] {X L : Type} [Fintype X] [DecidableEq X]
    [Fintype L] [DecidableEq L] {V Z : Matrix X L ℂ} {r : ℝ}

def logIter (V Z : Matrix X L ℂ) : ℕ → Matrix X L ℂ :=
  Nat.rec Z (fun _ T => logDiff V T)

theorem logIter_zero (V Z : Matrix X L ℂ) : logIter V Z 0 = Z := rfl

theorem logIter_succ (V Z : Matrix X L ℂ) (n : ℕ) :
    logIter V Z (n+1) = logDiff V (logIter V Z n) := rfl

theorem logIter_embed (s : SVDBasis V) (h : RelativeGram V Z r) (n : ℕ) :
    logIter V Z n = s.embed (Matrix.of fun i j => ((s.freq i j ^ n : ℝ) : ℂ) * s.coord Z i j) := by
  induction n with
  | zero =>
    simp only [logIter_zero,pow_zero,Complex.ofReal_one,one_mul]
    exact (s.embed_coord h).symm
  | succ n ih =>
    rw [logIter_succ,ih,logDiff,s.left_mul,s.right_mul]
    rw [show ∀ W T, s.embed W - s.embed T = s.embed (W-T) from
      fun W T => by simp only [SVDBasis.embed,Matrix.mul_sub,Matrix.sub_mul]]
    congr 1
    ext i j
    simp only [Matrix.sub_apply,realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal,
      Matrix.of_apply,SVDBasis.freq,pow_succ,Complex.ofReal_mul,Complex.ofReal_sub]
    ring

theorem spectral_power (h : RelativeGram V Z r) (n : ℕ) :
    spectral V Z (fun z => z^n) = ip Z (logIter V Z n) := by
  let s := Classical.choice (svd_exists V)
  change s.moment Z (fun z => z^n) = _
  rw [logIter_embed s h]
  have hh : s.embed (s.coord Z) = Z := s.embed_coord h
  conv_rhs => arg 1; rw [← hh]
  rw [s.embed_ip,ip,hsInner_apply,SVDBasis.moment]
  simp only [Complex.re_sum,Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm,Complex.re_ofReal_mul,mul_comm (star _),Complex.star_def,
    Complex.mul_conj,Complex.ofReal_re]

theorem approximate_logIter {V Z : U → Matrix X L ℂ}
    (hv : Continuous V) (hz : Continuous Z) (n : ℕ) :
    ContinuousApprox (fun x => logIter (V x) (Z x) n) := by
  induction n with
  | zero => exact ContinuousApprox.fixed hz
  | succ n ih =>
    obtain ⟨f,hf,he⟩ := ih
    refine ⟨fun k x => cfc (cutLog k) (V x * (V x)ᴴ) * f k x -
      f k x * cfc (cutLog k) ((V x)ᴴ * V x),fun k => ?_,fun x => ?_⟩
    · exact ((continuous_cut_cfc (hv.matrix_mul hv.matrix_conjTranspose)
        (fun _ => (posSemidef_self_mul_conjTranspose _).isHermitian) k).matrix_mul (hf k)).sub
        ((hf k).matrix_mul (continuous_cut_cfc (hv.matrix_conjTranspose.matrix_mul hv)
          (fun _ => (posSemidef_conjTranspose_mul_self _).isHermitian) k))
    filter_upwards [he x,log_exact (V x * (V x)ᴴ),log_exact ((V x)ᴴ * V x)] with k hk hl hr
    rw [hk,hl,hr,logIter_succ,logDiff,logLeft,logRight]

end StrongAdditivity.IntegralProbe
