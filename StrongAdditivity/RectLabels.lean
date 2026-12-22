import StrongAdditivity.RowSupport
import StrongAdditivity.BlockAdjoint

/-! # Matched isometries between different block sizes -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {I A D B E : Type} [Fintype I] [Nonempty I]
    [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {K : I → Matrix B E ℂ} {L R : I → ReferenceIsometry D A}
    {m n : Matching I}

def liftIso (M : B → ReferenceIsometry D A) : Matrix (B × A) (B × D) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then (M x.1).matrix x.2 y.2 else 0

theorem liftIso_sq (M : B → ReferenceIsometry D A) :
    (liftIso M)ᴴ * liftIso M = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  have hh := congrArg (fun Z : CMatrix D => Z x y) (M i).isometry
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] at hh
  by_cases h : i = j
  · subst j
    simpa [Matrix.mul_apply,liftIso,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite,
      Finset.sum_ite_irrel] using hh
  simp [Matrix.mul_apply,liftIso,Fintype.sum_prod_type,mul_ite,Finset.sum_ite_irrel,h,Ne.symm h]

omit [DecidableEq E] [Fintype E]
    [Fintype B] [DecidableEq B] [Fintype I] in
theorem iso_labels (hr : RowSupport m K) (he : ∀ i, L (m.mate i) = L i) :
    ∃ M : B → ReferenceIsometry D A, ∀ i b e, K i b e ≠ 0 → M b = L i := by
  classical
  have hx (b) : ∃ Z : ReferenceIsometry D A, ∀ i e, K i b e ≠ 0 → Z = L i := by
    by_cases h : ∃ i e, K i b e ≠ 0
    · obtain ⟨i,e,hi⟩ := h
      refine ⟨L i,?_⟩
      intro j f hj
      rcases hr i j b e f hi hj with rfl|rfl
      · rfl
      exact (he i).symm
    exact ⟨L (Classical.arbitrary I),fun i e hi => False.elim (h ⟨i,e,hi⟩)⟩
  choose M hM using hx
  exact ⟨M,fun i b e => hM b i e⟩

omit [Fintype E] [DecidableEq E] [Nonempty I] in
theorem combine_left_iso {F : Type} (Y : I → Matrix D F ℂ)
    {M : B → ReferenceIsometry D A} (h : ∀ i b e, K i b e ≠ 0 → M b = L i) :
    combine K (fun i => (L i).matrix * Y i) = liftIso M * combine K Y := by
  rw [combine_tensor,combine_tensor,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ext ⟨b,x⟩ ⟨e,y⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,liftIso,of_apply,ite_mul,
    Matrix.kroneckerMap_apply,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,
    Finset.mem_univ,↓reduceIte,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : K i b e = 0
  · simp [he]
  rw [h i b e he]
  ring

theorem G_left_iso {F : Type} [Fintype F] [DecidableEq F]
    (hr : RowSupport m K) (he : ∀ i, L (m.mate i) = L i) (Y : I → Matrix D F ℂ) :
    G (combine K (fun i => (L i).matrix * Y i)) = G (combine K Y) := by
  obtain ⟨M,hM⟩ := iso_labels hr he
  rw [combine_left_iso Y hM,G_left _ _ (liftIso_sq M)]

def spread (L R : I → ReferenceIsometry D A) (Y : I → CMatrix D) : I → CMatrix A :=
  fun i => (L i).matrix * Y i * (R i).matrixᴴ

theorem G_spread (hr : RowSupport m K) (hc : RowSupport n (adjBlocks K))
    (hl : ∀ i, L (m.mate i) = L i) (hp : ∀ i, R (n.mate i) = R i) (Y : I → CMatrix D) :
    G (combine K (spread L R Y)) = G (combine K Y) := by
  have he : spread L R Y = (fun i => (L i).matrix * (Y i * (R i).matrixᴴ)) := by
    funext i; rw [spread,Matrix.mul_assoc]
  rw [he,G_left_iso hr hl,← G_adj,← combine_adj]
  have ht : adjBlocks (fun i => Y i * (R i).matrixᴴ) =
      (fun i => (R i).matrix * adjBlocks Y i) := by
    funext i; rw [adjBlocks,adjBlocks,conjTranspose_mul,conjTranspose_conjTranspose]
  rw [ht,G_left_iso hc hp,combine_adj,G_adj]

end StrongAdditivity.IntegralProbe
