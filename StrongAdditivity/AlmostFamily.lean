import StrongAdditivity.PinchingSequence
import StrongAdditivity.WeightedProducts

/-! # Stability of weighted commutation under simultaneous approximation -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {I : Type} {s : DecayScale} {H G : SeqMat A} {M N : I → SeqMat A}

namespace DecayScale

structure AlmostFamily (s : DecayScale) (H : SeqMat A) (M : I → SeqMat A) : Prop where
  bound : s.HSBound H
  self : seqAdj H = H
  herm : ∀ i, seqAdj (M i) = M i
  control : ∀ i, s.Controlled H (M i)
  pair : ∀ i k, s.WComm H (M i) (M k)

namespace AlmostFamily

variable (h : s.AlmostFamily H M)
include h

theorem product (hp : ∀ i, s.Poly (N i)) (hg : s.Near H G)
    (he : ∀ i, s.Near (M i * H) (N i * G)) (i k : I) :
    s.Near (M i * M k * H) (N i * N k * G) := by
  have hi := (he i).trans (hg.symm.left (hp i))
  refine (weighted_factor (h.control i).poly (hp i) (h.control k).poly (h.control k).root hi).trans ?_
  rw [mul_assoc,mul_assoc]
  exact (he k).left (hp i)

theorem transfer (hb : s.HSBound G) (hs : seqAdj G = G) (hn : ∀ i, seqAdj (N i) = N i)
    (hp : ∀ i, s.Poly (N i)) (hg : s.Near H G)
    (he : ∀ i, s.Near (M i * H) (N i * G)) : s.AlmostFamily G N := by
  refine ⟨hb,hs,hn,fun i => ⟨hp i,?_⟩,fun i k => ?_⟩
  · have hi := (he i).adj
    rw [seqAdj_mul,seqAdj_mul,hn,h.herm,hs,h.self] at hi
    exact hi.symm.trans ((h.control i).root.trans (he i))
  · exact (h.product hp hg he i k).symm.trans
      (Near.trans (h.pair i k) (h.product hp hg he k i))

theorem commute_test (k i : I) : s.Near (M k * (M i * H)) (M i * H * M k) := by
  rw [← mul_assoc]
  refine Near.trans (h.pair k i) ?_
  rw [mul_assoc,mul_assoc]
  exact (h.control k).root.symm.left (h.control i).poly

end AlmostFamily
end DecayScale

theorem SeqPinch.on_product (P : SeqPinch A) {X : SeqMat A} (hx : s.Poly X)
    (hg : s.Near H (P.pin H)) (he : s.Near (X*H) (P.pin (X*H))) :
    s.Near (X*H) (P.pin X * P.pin H) := by
  rw [← P.pin_mul]
  exact he.trans (P.near (hg.left hx))

end StrongAdditivity
