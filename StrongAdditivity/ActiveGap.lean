import StrongAdditivity.KernelProjection

/-! # The orthogonal kernel splitting and a positive gap on the range -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]
  {X Y P Q T V W : CMatrix A} {a b s r δ μ : ℝ}

/-- Projection onto the support. -/
def activePart (X : CMatrix A) := 1 - kerPart X

theorem active_herm (hx : X.IsHermitian) : (activePart X)ᴴ = activePart X := by
  rw [activePart,conjTranspose_sub,conjTranspose_one,(ker_herm hx).eq]

theorem active_idem (hx : X.IsHermitian) : activePart X * activePart X = activePart X := by
  rw [activePart,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    ker_idem hx,sub_self,sub_zero]

theorem ker_active (hx : X.IsHermitian) : kerPart X * activePart X = 0 := by
  rw [activePart,Matrix.mul_sub,Matrix.mul_one,ker_idem hx,sub_self]

theorem active_ker (hx : X.IsHermitian) : activePart X * kerPart X = 0 := by
  rw [activePart,Matrix.sub_mul,Matrix.one_mul,ker_idem hx,sub_self]

theorem ker_mul (hx : X.IsHermitian) : kerPart X * X = 0 := by
  simpa only [conjTranspose_mul,(ker_herm hx).eq,hx.eq,conjTranspose_zero]
    using congrArg Matrix.conjTranspose (mul_ker hx)

theorem active_mul_self (hx : X.IsHermitian) : activePart X * X = X := by
  rw [activePart,Matrix.sub_mul,Matrix.one_mul,ker_mul hx,sub_zero]

theorem self_mul_active (hx : X.IsHermitian) : X * activePart X = X := by
  rw [activePart,Matrix.mul_sub,Matrix.mul_one,mul_ker hx,sub_zero]

theorem active_le (hx : X.IsHermitian) :
    0 ≤ activePart X ∧ activePart X ≤ 1 :=
  ⟨sub_nonneg.mpr (ker_le hx).2,sub_le_self _ (ker_le hx).1⟩

theorem split_space (X V : CMatrix A) : kerPart X * V + activePart X * V = V := by
  rw [← Matrix.add_mul,activePart,add_comm (kerPart X),sub_add_cancel,Matrix.one_mul]

theorem active_gap_of_spectrum (hx : X.IsHermitian)
    (hd : ∀ i, hx.eigenvalues i ≠ 0 → δ ≤ hx.eigenvalues i) :
    δ • activePart X ≤ X := by
  let U := hx.eigenvectorUnitary
  rw [← inFrame_mono_iff U,activePart,inFrame_smul,inFrame_sub,inFrame_one,
    kerPart,frame_cfc (hermitian_frame hx),hermitian_frame hx]
  have he : (1 : CMatrix A) - realDiag (fun i => if hx.eigenvalues i = 0 then 1 else 0) =
      realDiag (fun i => if hx.eigenvalues i = 0 then 0 else 1) := by
    ext i j
    by_cases hi : i = j
    · subst j
      by_cases ht : hx.eigenvalues i = 0 <;> simp [realDiag,ht]
    simp [realDiag,hi]
  rw [he,realDiag_smul]
  exact realDiag_mono (fun i => by by_cases h : hx.eigenvalues i = 0 <;> simp [h,hd i])

theorem active_gap (hx : 0 ≤ X) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ • activePart X ≤ X ∧
       ∀ i, (nonneg_iff_posSemidef.mp hx).isHermitian.eigenvalues i ≠ 0 →
         δ ≤ (nonneg_iff_posSemidef.mp hx).isHermitian.eigenvalues i := by
  let d := (nonneg_iff_posSemidef.mp hx).isHermitian.eigenvalues
  have hp (i) : 0 ≤ d i := (nonneg_iff_posSemidef.mp hx).eigenvalues_nonneg i
  let s := insert (1:ℝ) ((Finset.univ.image d).filter (0 < ·))
  have h₁ : (1:ℝ) ∈ s := Finset.mem_insert_self _ _
  let hn : s.Nonempty := ⟨1,h₁⟩
  have hd : ∀ i, d i ≠ 0 → s.min' hn ≤ d i := fun i hi =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
        (hp i).lt_of_ne (Ne.symm hi)⟩))
  refine ⟨s.min' hn,?_,Finset.min'_le _ _ h₁,active_gap_of_spectrum
    (nonneg_iff_posSemidef.mp hx).isHermitian hd, hd⟩
  have hm := s.min'_mem hn
  rcases Finset.mem_insert.mp hm with he|he
  · exact he.symm ▸ one_pos
  exact (Finset.mem_filter.mp he).2

end StrongAdditivity.IntegralProbe
