import StrongAdditivity.KernelProjection
import StrongAdditivity.SVDBasis

/-! # Selecting a common coordinate space after removing the kernel -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X E T H : CMatrix A} {s r L : ℝ}

def active (X : CMatrix A) := 1 - kerPart X

theorem active_mul (hx : X.IsHermitian) : active X * X = X := by
  have he := congrArg Matrix.conjTranspose (mul_ker hx)
  rw [conjTranspose_mul,hx.eq,(ker_herm hx).eq,conjTranspose_zero] at he
  rw [active,Matrix.sub_mul,Matrix.one_mul,he,sub_zero]

theorem active_inverse (hx : X.IsHermitian) :
    cfc (fun t : ℝ => t⁻¹) X * X = active X := by
  apply inFrame_inj hx.eigenvectorUnitary
  rw [inFrame_mul,active,inFrame_sub,inFrame_one,kerPart,frame_cfc (hermitian_frame hx),
    frame_cfc (hermitian_frame hx),hermitian_frame hx,realDiag_mul]
  ext i j
  by_cases hi : i = j
  · subst j
    by_cases hz : hx.eigenvalues i = 0 <;> simp [realDiag,hz]
  simp [realDiag,hi]

theorem active_rank (hx : X.IsHermitian) : (active X).rank = X.rank := by
  apply le_antisymm
  · rw [← active_inverse hx]
    exact Matrix.rank_mul_le_right _ _
  exact (congrArg Matrix.rank (active_mul hx)).symm.trans_le (Matrix.rank_mul_le_left _ _)

theorem active_iso (hx : X.IsHermitian) {n : ℕ} (hn : X.rank = n) :
    ∃ V : ReferenceIsometry (Fin n) A, V.matrix * V.matrixᴴ = active X := by
  classical
  let d := hx.eigenvalues
  let U := hx.eigenvectorUnitary
  let J := {i // d i ≠ 0}
  let e : Fin n ≃ J := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,← hn]
    exact hx.rank_eq_card_non_zero_eigs)
  let L := selectColumns U (e.toEmbedding.trans (Function.Embedding.subtype (fun i => d i ≠ 0)))
  refine ⟨L,?_⟩
  have he : active X = outFrame U (realDiag (fun i => if d i ≠ 0 then 1 else 0)) := by
    apply inFrame_inj U
    rw [in_out_frame,active,inFrame_sub,inFrame_one,kerPart,frame_cfc (hermitian_frame hx)]
    ext i j
    by_cases hj : i = j
    · subst j
      by_cases hd : d i = 0 <;> simp [realDiag,show hx.eigenvalues = d from rfl,hd]
    simp [realDiag,hj]
  rw [he,outFrame,Matrix.star_eq_conjTranspose]
  ext i j
  let f (k : A) := (U : CMatrix A) i k * star ((U : CMatrix A) j k)
  rw [Matrix.mul_apply,Matrix.mul_apply]
  change (∑ k : Fin n, f (e k).val) = _
  rw [Equiv.sum_comp e (fun k => f k.val)]
  have hf : (∑ k : J, f k.val) = ∑ k : A, if d k ≠ 0 then f k else 0 := by
    have hh := Fintype.sum_subtype_add_sum_subtype (fun k => d k ≠ 0)
      (fun k => if d k ≠ 0 then f k else 0)
    rw [← hh,Finset.sum_eq_zero (s := (Finset.univ : Finset {k : A // ¬ d k ≠ 0}))
      (f := fun k => if d k.val ≠ 0 then f k.val else 0) (fun k _ => ite_eq_right k.property),add_zero]
    exact Finset.sum_congr rfl fun k _ => (ite_eq_left k.property).symm
  rw [hf]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : d k = 0 <;> simp [f,realDiag,hk,Matrix.mul_diagonal]

end StrongAdditivity.IntegralProbe
