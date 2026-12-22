import StrongAdditivity.LogResponse
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Directional derivatives of real qubit coordinates -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

structure Moves (F : ℝ → Q) (V : Q) (t : ℝ) : Prop where
  m : HasDerivAt (fun s => massQ (F s)) (massQ V) t
  x : HasDerivAt (fun s => off (F s)) (off V) t
  z : HasDerivAt (fun s => diff (F s)) (diff V) t

variable {F G : ℝ → Q} {V U : Q} {t : ℝ}

theorem Moves.add (h : Moves F V t) (g : Moves G U t) :
    Moves (fun s => F s + G s) (V+U) t :=
  ⟨h.m.add g.m,h.x.add g.x,h.z.add g.z⟩

theorem still (A : Q) (s : ℝ) : Moves (fun _ => A) 0 s :=
  ⟨hasDerivAt_const _ _,hasDerivAt_const _ _,hasDerivAt_const _ _⟩

theorem Moves.pair (h : Moves F V t) (g : Moves G U t) :
    HasDerivAt (fun s => Bloch.pair (F s) (G s))
      (Bloch.pair V (G t) + Bloch.pair (F t) U) t := by
  have hd := (h.m.mul g.m).add ((h.x.mul g.x).add (h.z.mul g.z))
  convert hd using 1
  · rfl
  unfold Bloch.pair dot
  ring

theorem Moves.radius (h : Moves F V t) (hr : 0 < rad (F t)) :
    HasDerivAt (fun s => rad (F s)) (along (F t) V) t := by
  have he : off (F t)^2 + diff (F t)^2 ≠ 0 := by
    rw [← rad_sq]
    exact pow_ne_zero _ hr.ne'
  have hd := ((h.x.pow 2).add (h.z.pow 2)).sqrt he
  convert hd using 1
  · rfl
  simp only [along,dot,rad,Pi.add_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem Moves.hi (h : Moves F V t) (hr : 0 < rad (F t)) :
    HasDerivAt (fun s => Bloch.hi (F s)) (up (F t) V) t :=
  (h.m.add (h.radius hr)).div_const 2

theorem Moves.lo (h : Moves F V t) (hr : 0 < rad (F t)) :
    HasDerivAt (fun s => Bloch.lo (F s)) (down (F t) V) t :=
  (h.m.sub (h.radius hr)).div_const 2

end StrongAdditivity.Bloch
