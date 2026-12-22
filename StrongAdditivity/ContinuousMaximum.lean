import StrongAdditivity.KernelReduction
import StrongAdditivity.IntegralContinuity
import StrongAdditivity.ContinuousScaleLaw

/-! # Exact attainment before and after deleting the common kernels -/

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

omit [DecidableEq I] in
theorem compact_unit (I A : Type) [Fintype I] [Fintype A] [DecidableEq A] :
    IsCompact {Z : I → CMatrix A | tupleMass Z = 1} := by
  apply (isCompact_gramDomain I A A 0).of_isClosed_subset (isClosed_eq continuous_mass_blocks
    continuous_const)
  intro Z hz
  have he : tupleMass Z = 1 := hz
  refine ⟨by linarith,fun i => ?_⟩
  rw [zero_smul]
  exact ⟨rowG_pos Z i,colG_pos Z i⟩

omit [DecidableEq E] in
theorem attain_unit (o : Ordering u) (hk : OrthogonalMap K (fun _ => 1)) (hc : C.IsHermitian)
    (hy : tupleMass Y = 1) :
    ∃ Z : I → CMatrix A, Attains o K C Z ∧ objective o K C Y ≤ objective o K C Z := by
  obtain ⟨Z,hz,hm⟩ := (compact_unit I A).exists_isMaxOn ⟨Y,hy⟩ (objective_cont o K C).continuousOn
  exact ⟨Z,⟨hz,fun W => homogeneous_bound W hk hc (fun _ hw => hm hw)⟩,hm hy⟩

variable [Nonempty I]

theorem invertible_max (o : Ordering u) (h : CycleData u K C a)
    (ho : SingleCycle u.row u.col) (hy : tupleMass Y = 1) :
    ∃ (n : ℕ) (_ : Nonempty (Fin n)) (Z : I → CMatrix (Fin n)), Attains o K C Z ∧
      objective o K C Y ≤ objective o K C Z ∧ ∀ i, IsUnit (Z i) := by
  obtain ⟨T,ht,hv⟩ := attain_unit o h.regular.orthogonal h.herm hy
  obtain ⟨n,hn,Z,hz,he,hu⟩ := ht.remove_kernels h ho
  exact ⟨n,hn,Z,hz,hv.trans_eq he.symm,hu⟩

end StrongAdditivity.IntegralProbe
