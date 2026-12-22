import StrongAdditivity.KernelEquality
import StrongAdditivity.ActiveSpace
import StrongAdditivity.Orbits

/-! # Propagation of the rank around the alternating cycle -/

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

omit [Fintype I] [DecidableEq I] in
theorem constant_cycle {J : Type} (h : SingleCycle u.row u.col) (f : I → J)
    (hr : ∀ i, f (u.row.mate i) = f i) (hc : ∀ i, f (u.col.mate i) = f i) (v i : I) :
    f i = f v := by
  rcases h v with ⟨a,p⟩ | ⟨a,b,d,e,g,p⟩
  · rcases p.covers i with rfl|rfl
    · rfl
    rw [← p.r₀,hr]
  have ha := (congrArg f p.r₀.symm).trans (hr v)
  have hb := (congrArg f p.c₁.symm).trans ((hc a).trans ha)
  have hd := (congrArg f p.r₂.symm).trans ((hr b).trans hb)
  have he := (congrArg f p.c₃.symm).trans ((hc d).trans hd)
  have hg := (congrArg f p.r₄.symm).trans ((hr e).trans he)
  rcases p.covers i with hi|hi|hi|hi|hi|hi <;> rw [hi] <;> assumption

def SharedKernels (u : Regulation I) (Y : I → CMatrix A) :=
  (∀ i, kerPart (rowG Y (u.row.mate i)) = kerPart (rowG Y i)) ∧
  (∀ i, kerPart (colG Y (u.col.mate i)) = kerPart (colG Y i))

theorem Attains.kernels (h : Attains o K C Y) (hk : RegularCoefficients K a)
    (ha : a ≤ 1) (hc : C.IsHermitian) : SharedKernels u Y := by
  obtain ⟨b,_,hb⟩ := budget_exists o K C a (objective o K C Y)
  obtain ⟨hr,hl⟩ := h.pressure hk ha hc hb le_rfl
  exact ⟨hr.row_kernel,hl.col_kernel⟩

omit [Fintype I] [DecidableEq I] in
theorem SharedKernels.ranks (h : SharedKernels u Y) (ho : SingleCycle u.row u.col)
    (v i : I) : (Y i).rank = (Y v).rank := by
  apply constant_cycle ho (fun j => (Y j).rank) _ _ v i
  · intro j
    have he (k) := active_rank (posSemidef_self_mul_conjTranspose (Y k)).isHermitian
    simp only [Matrix.rank_self_mul_conjTranspose] at he
    rw [← he,← he j,active,active]
    exact congrArg (fun Z : CMatrix A => Matrix.rank (1-Z)) (h.1 j)
  intro j
  have he (k) := active_rank (posSemidef_conjTranspose_mul_self (Y k)).isHermitian
  simp only [Matrix.rank_conjTranspose_mul_self] at he
  rw [← he,← he j,active,active]
  exact congrArg (fun Z : CMatrix A => Matrix.rank (1-Z)) (h.2 j)

omit [Fintype I] [DecidableEq I] in
theorem select_active {n : ℕ} (m : Matching I) (X : I → CMatrix A)
    (hx : ∀ i, (X i).IsHermitian) (hn : ∀ i, (X i).rank = n)
    (hm : ∀ i, kerPart (X (m.mate i)) = kerPart (X i)) :
    ∃ V : I → ReferenceIsometry (Fin n) A, (∀ i, V (m.mate i) = V i) ∧
      ∀ i, (V i).matrix * (V i).matrixᴴ = active (X i) := by
  let S := {P : CMatrix A // ∃ W : ReferenceIsometry (Fin n) A, W.matrix*W.matrixᴴ = P}
  let e : I → S := fun i => ⟨active (X i),active_iso (hx i) (hn i)⟩
  let v : S → ReferenceIsometry (Fin n) A := fun p => p.property.choose
  refine ⟨fun i => v (e i), fun i => congrArg v ?_,fun i => (e i).property.choose_spec⟩
  exact Subtype.ext (congrArg (fun Z : CMatrix A => 1-Z) (hm i))

end StrongAdditivity.IntegralProbe
