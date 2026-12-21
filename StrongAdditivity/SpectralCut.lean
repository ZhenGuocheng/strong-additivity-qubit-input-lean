import StrongAdditivity.Polar
import StrongAdditivity.FrameOrder

/-! # Spectral cuts and testing operator inequalities on a band -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]

omit [Fintype A] in
theorem realDiag_mono {d e : A → ℝ} (h : ∀ i, d i ≤ e i) :
    realDiag d ≤ realDiag e := by
  have he : realDiag e - realDiag d = realDiag (fun i => e i - d i) := by
    ext i j
    by_cases hi : i = j <;> simp [realDiag, hi]
  rw [← sub_nonneg, he, nonneg_iff_posSemidef, realDiag, Matrix.posSemidef_diagonal_iff]
  exact fun i => ⟨sub_nonneg.mpr (h i),rfl⟩

omit [Fintype A] in
theorem realDiag_smul (d : A → ℝ) (r : ℝ) :
    r • realDiag d = realDiag (fun i => r * d i) := by
  ext i j
  by_cases h : i = j <;> simp [realDiag, h, Complex.real_smul]

theorem realDiag_one (A : Type) [DecidableEq A] : realDiag (fun _ : A => 1) = 1 := by
  simp [realDiag]

def cut (U : BasisU A) (s : Finset A) :=
  outFrame U (realDiag (fun i => if i ∈ s then 1 else 0))

variable (U : BasisU A) (s : Finset A)

@[simp] theorem frame_cut : inFrame U (cut U s) =
    realDiag (fun i => if i ∈ s then 1 else 0) := in_out_frame _ _

@[simp] theorem cut_adjoint : (cut U s)ᴴ = cut U s := by
  apply inFrame_inj U
  rw [inFrame_adjoint, frame_cut, realDiag_adjoint]

@[simp] theorem cut_idem : cut U s * cut U s = cut U s := by
  apply inFrame_inj U
  rw [inFrame_mul, frame_cut, realDiag_mul]
  congr 1
  funext i
  split <;> simp

theorem cut_mono : cut U s ≤ 1 := by
  rw [← inFrame_mono_iff U, frame_cut, inFrame_one, ← realDiag_one A]
  apply realDiag_mono
  intro i
  split <;> simp

theorem cut_positive : 0 ≤ cut U s := by
  simpa only [cut_adjoint, cut_idem] using (posSemidef_self_mul_conjTranspose (cut U s)).nonneg

theorem cut_comm {X : CMatrix A} {d : A → ℝ} (h : inFrame U X = realDiag d) :
    cut U s * X = X * cut U s := by
  apply inFrame_inj U
  rw [inFrame_mul, inFrame_mul, frame_cut, h, realDiag_mul, realDiag_mul]
  congr 1
  funext i
  exact mul_comm _ _

theorem cut_compress {X : CMatrix A} {d : A → ℝ} (h : inFrame U X = realDiag d) :
    inFrame U (cut U s * X * cut U s) =
      realDiag (fun i => if i ∈ s then d i else 0) := by
  rw [inFrame_mul, inFrame_mul, frame_cut, h, realDiag_mul, realDiag_mul]
  congr 1
  funext i
  split <;> simp

theorem diagonal_le_scalar {X : CMatrix A} {d : A → ℝ} (he : inFrame U X = realDiag d)
    {r : ℝ} (hr : ∀ i, d i ≤ r) : X ≤ r • (1 : CMatrix A) := by
  rw [← inFrame_mono_iff U, he, inFrame_smul, inFrame_one, ← realDiag_one A, realDiag_smul]
  apply realDiag_mono
  simpa using hr

theorem sandwich_cut_mono {X Y : CMatrix A} (h : X ≤ Y) :
    cut U s * X * cut U s ≤ cut U s * Y * cut U s := by
  simpa only [cut_adjoint] using conj_mono h (cut U s)

end StrongAdditivity
