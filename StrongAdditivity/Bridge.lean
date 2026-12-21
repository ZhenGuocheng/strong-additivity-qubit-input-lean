import StrongAdditivity.Intertwiner

/-! # Invertible changes of coordinates for a pair of actions -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y Z : SeqMat A}

structure Bridge (s : DecayScale) (X Y : SeqMat A) where
  toWire : Wire s X Y
  back : Wire s Y X
  cancel : toWire.comp back = Wire.id s Y
  reverse : back.comp toWire = Wire.id s X

namespace Bridge

def refl (s : DecayScale) (X : SeqMat A) : Bridge s X X :=
  ⟨.id _ _,.id _ _,Wire.id_comp _,Wire.id_comp _⟩

def symm (f : Bridge s X Y) : Bridge s Y X := ⟨f.back,f.toWire,f.reverse,f.cancel⟩

def comp (f : Bridge s Y Z) (g : Bridge s X Y) : Bridge s X Z where
  toWire := f.toWire.comp g.toWire
  back := g.back.comp f.back
  cancel := by rw [Wire.assoc,← Wire.assoc g.toWire,g.cancel,Wire.id_comp,f.cancel]
  reverse := by rw [Wire.assoc,← Wire.assoc f.back,f.reverse,Wire.id_comp,g.reverse]

def push (f : Bridge s X Y) (P : Wire s X X) : Wire s Y Y :=
  f.toWire.comp (P.comp f.back)

@[simp] theorem refl_push (P : Wire s X X) : (refl s X).push P = P := by
  simp only [push,refl,Wire.comp_id,Wire.id_comp]

theorem comp_push (f : Bridge s Y Z) (g : Bridge s X Y) (P : Wire s X X) :
    (f.comp g).push P = f.push (g.push P) := by simp only [comp,push,Wire.assoc]

theorem push_map (f : Bridge s X Y) (P : Wire s X X) :
    (f.push P).comp f.toWire = f.toWire.comp P := by
  rw [push,Wire.assoc,Wire.assoc,f.reverse,Wire.comp_id]

theorem push_same (f : Bridge s X Y) {P Q : Wire s X X} (h : P.Same Q) :
    (f.push P).Same (f.push Q) := (h.right _).left _

theorem push_iff (f : Bridge s X Y) {P : Wire s X X} {Q : Wire s Y Y} :
    (f.push P).Same Q ↔ (f.toWire.comp P).Same (Q.comp f.toWire) := by
  constructor
  · intro h
    rw [← f.push_map P]
    exact h.right _
  · intro h
    have he := h.right f.back
    rw [Wire.assoc,Wire.assoc,f.cancel,Wire.comp_id] at he
    exact he

theorem push_L (f : Bridge s X Y) (P : Wire s X X) (h : f.toWire.L = 1) :
    (f.push P).L = P.L := by
  have he := congrArg Wire.L (f.push_map P)
  change (f.push P).L * f.toWire.L = f.toWire.L * P.L at he
  rwa [h,one_mul,mul_one] at he

theorem push_R (f : Bridge s X Y) (P : Wire s X X) (h : f.toWire.R = 1) :
    (f.push P).R = P.R := by
  have he := congrArg Wire.R (f.push_map P)
  change (f.push P).R * f.toWire.R = f.toWire.R * P.R at he
  rwa [h,one_mul,mul_one] at he

end Bridge
end StrongAdditivity
