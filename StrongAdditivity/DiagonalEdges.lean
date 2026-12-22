import StrongAdditivity.CompressedCycle
import StrongAdditivity.DiagonalizePartition

/-! # Reconstruction on the spanning tree and its one closing edge -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Frequency IntegralProbe Filter
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i k l : I} {τ σ : ℕ → ℝ} {P Q : SeqMat w.Sizes} {m : LinkKind} {a b c : ℝ}
variable {v d e f g : I} {n : ℕ}
variable [DecidableEq I] [Nonempty I] [DecidableEq E] {o : Ordering u}

namespace TreeFrame
variable (T : w.TreeFrame v)

theorem diagonal_edges (h : CycleData u K C a) (ha : a ≤ 1/2)
    (hm : Maximizing w o c) (hc : SingleCycle u.row u.col) :
    ∃ (Q : (j : ℕ) → BasisU (w.Sizes j)) (X : I → SeqMat w.Sizes),
      (∀ i, VanishingHS (seqAdj (T.L i) * w.block i * T.R i) (X i)) ∧
      ∀ i j, ∃ z, inFrame (Q j) (X i j) = diagonal z := by
  obtain ⟨t,_,hp⟩ := T.compressed h ha hm hc
  have hd (j : ℕ) : HS ((T.partition t).rounded j) ≤ √2 := by
    apply (T.partition_mass t j).trans
    rw [T.H_hs]
    exact (HS_le_mass (w j).Y v).trans (Real.sqrt_le_sqrt (w j).upper)
  obtain ⟨Q,Y,Z,hy,hz,dy,dz⟩ := hp.diagonalize hd
  refine ⟨Q,fun i => if i = v then Z i else Y i,?_,?_⟩
  · intro i
    rw [T.factor]
    by_cases hi : i = v
    · simpa only [hi,↓reduceIte] using hz v
    · simpa only [hi,↓reduceIte,mul_one] using hy i
  · intro i j
    by_cases hi : i = v
    · simpa only [hi,↓reduceIte] using dz v j
    · simpa only [hi,↓reduceIte] using dy i j

end TreeFrame

end StrongAdditivity.Regulation.Samples
