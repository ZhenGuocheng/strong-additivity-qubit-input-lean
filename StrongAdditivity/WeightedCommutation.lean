import StrongAdditivity.Central

/-! # Replacing a factor in a weighted commutation relation -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT Filter Topology

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X : SeqMat A} {M N : SeqMat A}

namespace Wire

theorem mutual_iff {P Q : Wire s X X} :
    P.Mutual Q ↔ s.Near (P.L * Q.L * X) (Q.L * P.L * X) := Iff.rfl

theorem mutual_right {P Q : Wire s X X} :
    P.Mutual Q ↔ s.Near (X * (P.R * Q.R)) (X * (Q.R * P.R)) :=
  same_iff

theorem mutual_replace {P Q : Wire s X X} (h : s.Near (P.L * X) (M * X)) :
    P.Mutual Q ↔ s.Near (M * Q.L * X) (Q.L * M * X) := by
  have he : s.Near (P.L * Q.L * X) (M * Q.L * X) := by
    rw [mul_assoc,mul_assoc,Q.map,← mul_assoc,← mul_assoc]
    exact h.right Q.right
  have he' : s.Near (Q.L * P.L * X) (Q.L * M * X) := by
    rw [mul_assoc,mul_assoc]
    exact h.left Q.left
  rw [mutual_iff]
  exact ⟨fun g => he.symm.trans (g.trans he'),fun g => he.trans (g.trans he'.symm)⟩

theorem mutual_replace_right {P Q : Wire s X X} (h : s.Near (X * P.R) (X * M)) :
    P.Mutual Q ↔ s.Near (X * (M * Q.R)) (X * (Q.R * M)) := by
  have he : s.Near (X * (P.R * Q.R)) (X * (M * Q.R)) := by
    rw [← mul_assoc,← mul_assoc]
    exact h.right Q.right
  have he' : s.Near (X * (Q.R * P.R)) (X * (Q.R * M)) := by
    rw [← mul_assoc,← mul_assoc,← Q.map,mul_assoc,mul_assoc]
    exact h.left Q.left
  rw [mutual_right]
  exact ⟨fun g => he.symm.trans (g.trans he'),fun g => he.trans (g.trans he'.symm)⟩

theorem Mutual.dual {P Q : Wire s X X} (h : P.Mutual Q) : P.dual.Mutual Q.dual := by
  have hh := (mutual_right.mp h).adj.symm
  simp only [seqAdj_mul,← mul_assoc] at hh
  exact hh

end Wire
end StrongAdditivity
