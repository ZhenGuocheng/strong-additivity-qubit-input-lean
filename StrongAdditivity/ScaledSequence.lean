import StrongAdditivity.PinchInverse
import StrongAdditivity.SquareComparison

/-! # Uniform operator bounds after scaling the pinched matrices -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Filter DecayScale
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y H G Z V D : SeqMat A} {P : SeqPinch A}

namespace SeqPinch

def scaled (P : SeqPinch A) (X : SeqMat A) : SeqMat A := fun j => (P j).scaled (X j)

theorem scaled_self (h : seqAdj X = X) (P : SeqPinch A) :
    seqAdj (P.scaled X) = P.scaled X :=
  funext fun j => (P j).scaled_self (X := X j) (congrFun h j)

theorem pin_scaled (P : SeqPinch A) (X : SeqMat A) :
    P.pin (P.scaled X) = P.scaled X := funext fun j => (P j).cut_scaled _

theorem pin_idem (P : SeqPinch A) (X : SeqMat A) :
    P.pin (P.pin X) = P.pin X := funext fun j => (P j).cut_idem _

theorem pin_rounded (P : SeqPinch A) : P.pin P.rounded = P.rounded :=
  funext fun j => (P j).cut_round

theorem pin_mul_left (P : SeqPinch A) (X Y : SeqMat A) :
    P.pin (P.pin X * Y) = P.pin X * P.pin Y := funext fun j => (P j).cut_mul_left _ _

theorem commute (h : P.pin X = X) : P.rounded * X = X * P.rounded := by
  simpa only [h] using P.comm X

theorem fixed_mul (hx : P.pin X = X) (hy : P.pin Y = Y) : P.pin (X*Y) = X*Y := by
  simpa only [hx,hy] using P.pin_mul X Y

theorem scaled_rounded (hp : ∀ j k, 0 < (P j).value k) (X : SeqMat A) :
    P.scaled X * P.rounded = P.pin X := funext fun j => (P j).scaled_round (hp j) _

theorem rounded_scaled (hp : ∀ j k, 0 < (P j).value k) (X : SeqMat A) :
    P.rounded * P.scaled X = P.pin X := funext fun j => (P j).round_scaled (hp j) _

theorem scaled_poly (h : s.SquareLE X P.rounded) (hp : ∀ j k, 0 < (P j).value k) :
    s.Poly (P.scaled X) := by
  obtain ⟨b,hb,hp',he⟩ := h.gram
  apply hb.sqrt.of_bound
  refine Eventually.of_forall fun j => ?_
  have hh : (P.rounded j)ᴴ = P.rounded j := (P j).round_adj
  have hl := he j
  rw [hh] at hl
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (P j).scaled_norm (hp j) (hp' j) hl

end SeqPinch

theorem DecayScale.SquareLE.pin (h : s.SquareLE H G) (hf : P.pin G = G) :
    s.SquareLE (P.pin H) G := by
  obtain ⟨b,hb,hp,he⟩ := h.gram
  refine ⟨P.self h.left_self,h.right_self,b,hb,hp,fun j => ?_⟩
  have hh := ((P j).cut_square (H j)).trans ((P j).cut_mono (he j))
  have hg : (G j)ᴴ = G j := congrFun h.right_self j
  have hh' : ((P j).cut (H j))ᴴ = (P j).cut (H j) := congrFun (P.self h.left_self) j
  have hf' : (P j).cut (G j * G j) = G j * G j :=
    congrFun (SeqPinch.fixed_mul hf hf) j
  rw [hh',hg,Pinching.cut_smul,hf'] at hh
  exact hh

end StrongAdditivity
