import StrongAdditivity.NearSequence

/-! # Intertwining pairs and their weighted equivalence -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y Z V : SeqMat A}

structure Wire (s : DecayScale) (X Y : SeqMat A) where
  L : SeqMat A
  R : SeqMat A
  left : s.Poly L
  right : s.Poly R
  map : L * X = Y * R

namespace Wire

def id (s : DecayScale) (X : SeqMat A) : Wire s X X :=
  ⟨1,1,.one s,.one s,by rw [one_mul,mul_one]⟩

def comp (f : Wire s Y Z) (g : Wire s X Y) : Wire s X Z where
  L := f.L * g.L
  R := f.R * g.R
  left := f.left.mul g.left
  right := f.right.mul g.right
  map := by rw [mul_assoc,g.map,← mul_assoc,f.map,mul_assoc]

def sub (f g : Wire s X Y) : Wire s X Y where
  L := f.L - g.L
  R := f.R - g.R
  left := f.left.sub g.left
  right := f.right.sub g.right
  map := by rw [sub_mul,f.map,g.map,mul_sub]

def dual (f : Wire s X Y) : Wire s (seqAdj Y) (seqAdj X) where
  L := seqAdj f.R
  R := seqAdj f.L
  left := f.right.adj
  right := f.left.adj
  map := by rw [← seqAdj_mul,← seqAdj_mul,f.map]

@[ext] theorem ext {f g : Wire s X Y} (hl : f.L = g.L) (hr : f.R = g.R) : f = g := by
  cases f
  cases g
  congr

@[simp] theorem id_comp (f : Wire s X Y) : (id s Y).comp f = f := by
  ext <;> simp [id,comp]

@[simp] theorem comp_id (f : Wire s X Y) : f.comp (id s X) = f := by
  ext <;> simp [id,comp]

theorem assoc (f : Wire s Z V) (g : Wire s Y Z) (k : Wire s X Y) :
    (f.comp g).comp k = f.comp (g.comp k) := by
  apply ext <;> simp only [comp,mul_assoc]

def Same (f g : Wire s X Y) : Prop := s.Near (f.L * X) (g.L * X)

variable {f g h : Wire s X Y}

@[refl] theorem Same.refl (f : Wire s X Y) : f.Same f := DecayScale.Near.refl _ _
@[symm] theorem Same.symm (h : f.Same g) : g.Same f := DecayScale.Near.symm h
theorem Same.trans (h₁ : f.Same g) (h₂ : g.Same h) : f.Same h := DecayScale.Near.trans h₁ h₂

instance : Trans (@Same A _ _ s X Y) (@Same A _ _ s X Y) (@Same A _ _ s X Y) where
  trans := Same.trans

theorem same_iff : f.Same g ↔ s.Near (Y * f.R) (Y * g.R) := by rw [Same,f.map,g.map]

theorem Same.left (h : f.Same g) (d : Wire s Y Z) : (d.comp f).Same (d.comp g) := by
  change s.Near (d.L * f.L * X) (d.L * g.L * X)
  rw [mul_assoc,mul_assoc]
  exact DecayScale.Near.left h d.left

theorem Same.right (h : f.Same g) (d : Wire s V X) : (f.comp d).Same (g.comp d) := by
  change s.Near (f.L * d.L * V) (g.L * d.L * V)
  rw [mul_assoc,mul_assoc,d.map,← mul_assoc,← mul_assoc]
  exact DecayScale.Near.right h d.right

theorem Same.dual (h : f.Same g) : f.dual.Same g.dual := by
  change s.Near (seqAdj f.R * seqAdj Y) (seqAdj g.R * seqAdj Y)
  rw [← seqAdj_mul,← seqAdj_mul]
  exact (same_iff.mp h).adj

end Wire
end StrongAdditivity
