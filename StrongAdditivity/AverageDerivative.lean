import StrongAdditivity.LogTests
import StrongAdditivity.SmoothedFunctional
import StrongAdditivity.FullUpper

/-! # The first variation controlled at the square root of the cutoff -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation
variable {I B E A : Type} [Fintype I] [DecidableEq I] [Fintype B] [Fintype E]
    [Fintype A] [DecidableEq A] {u : Regulation I} {a p : ℝ} {S : GainMap I}
variable {F : Average I} {P : GainMap I → Prop} {C : CMatrix I} {b t : ℝ}

def firstForm (F : Average I) (C : CMatrix I) (Y Z : I → CMatrix A) :=
  F (fun S => S.vel Y Z) - 2 * costPair C Y Z

theorem first_scale (h : Functional P F) (C : CMatrix I) (Y Z : I → CMatrix A) (t : ℝ) :
    firstForm F C Y (t • Z) = t * firstForm F C Y Z := by
  have he : (fun S : GainMap I => S.vel Y (t • Z)) = fun S => t * S.vel Y Z := by
    funext S
    rw [GainMap.vel,GainMap.vel,gainVelocity,gainVelocity,combine_smul,ip_smul]
    ring
  rw [firstForm,firstForm,he,h.scale,costPair_smul]
  ring

variable [Nonempty I] [Nonempty A] (h : Functional (Active u B E a p) F)
include h

theorem average_taylor (Y Z : I → CMatrix A) (ht : 0 < t) (ht' : t ≤ 1) :
    |(value F (stepBlocks Y Z t) - value F Y) / t - F (fun S => S.vel Y Z)| ≤
      gainError B Y Z * √t * mass F := by
  unfold value
  rw [← h.sub (Test.value _ _) (Test.value _ _),← h.div]
  refine h.compare (((Test.value _ _).sub (Test.value _ _)).div _) (Test.vel _ _ _) ?_
  rintro S ⟨_,hs⟩
  rw [div_sub' ht.ne',abs_div,abs_of_pos ht,div_le_iff₀ ht]
  apply (S.taylor Y Z ht.le ht').trans
  unfold gainError
  convert mul_le_mul_of_nonneg_right hs.factor
    (by positivity : 0 ≤ t * 2 * √(tupleMass Y + tupleMass Z + 1) * √t * √(tupleMass Z))
    using 1 <;> ring

theorem gradient_upper (hd : Dominated F C) (hc : C.IsHermitian)
    (hp : 0 < p) (hp' : p ≤ 1) (Y Z : I → CMatrix A)
    (hg : (blockCost C Y).re - value F Y ≤ b * p^112) :
    firstForm F C Y Z ≤ b*p^48 + p^64 * (blockCost C Z).re +
      gainError B Y Z * p^32 * mass F := by
  let T : Trial I A := ⟨Y,0,Z,0,p^64,0,0⟩
  have ht := T.full_line_bound hd hc hp rfl (b := b) hg
  dsimp only [T] at ht
  have hr := average_taylor h Y Z (pow_pos hp 64) (pow_le_one₀ hp.le hp')
  have he : √(p^64) = p^32 := by
    rw [show 64 = 32*2 by decide,pow_mul,Real.sqrt_sq (by positivity)]
  rw [he] at hr
  unfold firstForm
  linarith only [ht,(abs_le.mp hr).1]

theorem averaged_gradient_bound (hd : Dominated F C) (hc : C.IsHermitian)
    (hp : 0 < p) (hp' : p ≤ 1) (Y Z : I → CMatrix A)
    (hg : (blockCost C Y).re - value F Y ≤ b * p^112) :
    |firstForm F C Y Z| ≤ b*p^48 + p^64 * (blockCost C Z).re +
      gainError B Y Z * p^32 * mass F := by
  refine abs_le.mpr ⟨?_,gradient_upper h hd hc hp hp' Y Z hg⟩
  have ht := gradient_upper h hd hc hp hp' Y ((-1:ℝ) • Z) hg
  have he : (blockCost C ((-1:ℝ) • Z)).re = (blockCost C Z).re := by
    change costPair C _ _ = costPair C Z Z
    rw [costPair_smul,costPair_symm hc _ Z,costPair_smul]
    ring
  rw [first_scale h,he,gainError,tupleMass_scale] at ht
  unfold gainError
  norm_num at ht
  exact neg_le.mp ht

end StrongAdditivity.IntegralProbe
