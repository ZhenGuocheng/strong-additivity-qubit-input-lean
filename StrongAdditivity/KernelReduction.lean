import StrongAdditivity.SpreadObjective
import StrongAdditivity.KernelRanks
import StrongAdditivity.CompressionBase

/-! # Reduction of a continuous maximizer to common positive block size -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Kronecker
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {Y : I → CMatrix A} {i : I} {W : CMatrix A}
variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {o : Ordering u}
    {c a b δ : ℝ}
variable [Nonempty I]

omit [Fintype I] [DecidableEq I] in
theorem SharedKernels.factors (h : SharedKernels u Y) (ho : SingleCycle u.row u.col) :
    ∃ (n : ℕ) (L R : I → ReferenceIsometry (Fin n) A) (Z : I → CMatrix (Fin n)),
      Aligned u L R ∧ spread L R Z = Y ∧ ∀ i, IsUnit (Z i) := by
  let v := Classical.arbitrary I
  let n := (Y v).rank
  have hr (i) : (rowG Y i).rank = n := by
    rw [rowG,Matrix.rank_self_mul_conjTranspose]; exact h.ranks ho v i
  have hc (i) : (colG Y i).rank = n := by
    rw [colG,Matrix.rank_conjTranspose_mul_self]; exact h.ranks ho v i
  obtain ⟨L,hl,hl'⟩ := select_active u.row (rowG Y)
    (fun i => (nonneg_iff_posSemidef.mp (rowG_pos Y i)).isHermitian) hr h.1
  obtain ⟨R,hR,hR'⟩ := select_active u.col (colG Y)
    (fun i => (nonneg_iff_posSemidef.mp (colG_pos Y i)).isHermitian) hc h.2
  refine ⟨n,L,R,fun i => (L i).matrixᴴ * Y i * (R i).matrix,⟨hl,hR⟩,?_,?_⟩
  · exact funext fun i => (reduce_one (Y := Y i) (hl' i) (hR' i)).1
  exact fun i => (reduce_one (Y := Y i) (hl' i) (hR' i)).2

theorem Attains.remove_kernels (h : Attains o K C Y) (hd : CycleData u K C a)
    (ho : SingleCycle u.row u.col) :
    ∃ (n : ℕ) (_ : Nonempty (Fin n)) (Z : I → CMatrix (Fin n)), Attains o K C Z ∧
      objective o K C Z = objective o K C Y ∧ ∀ i, IsUnit (Z i) := by
  obtain ⟨n,L,R,Z,hl,he,hu⟩ := (h.kernels hd.regular hd.small hd.herm).factors ho
  have hh : Attains o K C (spread L R Z) := he.symm ▸ h
  have ht := hl.reduce hd hh
  exact ⟨n,nonempty_of_mass (by rw [ht.unit]; norm_num : 0 < tupleMass Z),Z,ht,
    (hl.objective_eq hd o Z).symm.trans (congrArg (objective o K C) he),hu⟩

end StrongAdditivity.IntegralProbe
