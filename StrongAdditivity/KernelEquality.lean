import StrongAdditivity.SchurLink
import StrongAdditivity.RankOneTests
import StrongAdditivity.FixedMaximum

/-! # Common left kernels on rows and common right kernels on columns -/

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

omit [Fintype I] [DecidableEq I] [DecidableEq A] in
theorem flat_of_zero (hx : Y i * Wᴴ = 0) : Flat Y i W := by
  intro t
  rw [gram_step,parabola,hx,conj_zero hx,zero_add,smul_zero,add_zero]

theorem Pressure.null_pure (hp : Pressure u Y b) (x : PureVector A)
    (hw : W*Wᴴ = x.state.matrix) (h₁ : Y i * Wᴴ = 0) (h₂ : (Y i)ᴴ * W = 0) :
    rowG Y (u.row.mate i) * W = 0 := by
  have hf := flat_of_zero h₁
  have hg : Flat (adjBlocks Y) i Wᴴ := flat_of_zero (by
    rw [adjBlocks,conjTranspose_conjTranspose,h₂])
  have hrow (t) : rowG (shiftOne Y i W t) i = rowG Y i + t^2 • (W*Wᴴ) := by
    rw [rowG,shift_at,hf t,rowG]
  have hcol (t) : colG Y i ≤ colG (shiftOne Y i W t) i := by
    have ht := hg t
    simp only [adjBlocks,conjTranspose_add,conjTranspose_smul,star_trivial,
      conjTranspose_conjTranspose] at ht
    rw [colG,colG,shift_at,conjTranspose_add,conjTranspose_smul,star_trivial,ht]
    exact le_add_of_nonneg_right (smul_nonneg (sq_nonneg t)
      (posSemidef_conjTranspose_mul_self _).nonneg)
  have hu (t) : penalty u Y (Ioc 0 1) +
      (link (rowG Y i + t^2 • (W*Wᴴ)) (rowG Y (u.row.mate i)) -
        link (rowG Y i) (rowG Y (u.row.mate i))) ≤ penalty u (shiftOne Y i W t) (Ioc 0 1) := by
    rw [link_change u i (fun _ => shift_away Y i W t),hrow]
    exact le_add_of_nonneg_right (sub_nonneg.mpr
      (link_mono (colG_pos _ _) (hcol t) (colG_pos _ _)))
  apply rank_one_link (L := b*hsSq W) x hw (rowG_pos _ _) (rowG_pos _ _)
    ((gram_zero_iff (Y i) W).mpr h₂)
  intro s hs
  have h₃ := hp i W hf (√s)
  have hl := hu (√s)
  have hr := hu (-√s)
  rw [neg_sq] at hr
  rw [Real.sq_sqrt hs.le] at h₃ hl hr
  linarith only [h₃,hl,hr]

/-- First test each rank-one direction supported in the kernel, then take
all columns of a matrix annihilated by the row Gram. -/
theorem Pressure.row_null (hp : Pressure u Y b) (i : I)
    {P : CMatrix A} (hx : rowG Y i * P = 0) :
    rowG Y (u.row.mate i) * P = 0 := by
  refine pure_null_tests ?_ hx
  intro x hz₀
  obtain ⟨U,hU⟩ := polar_form (Y i)
  obtain ⟨h₁,h₂⟩ := polar_null hU x.state.pos.isHermitian hz₀
  have hz := hp.null_pure (i := i) x (pure_rotation x U) h₁ h₂
  rw [← Matrix.mul_assoc] at hz
  have he := congrArg (fun Z : CMatrix A => Z * (U : CMatrix A)ᴴ) hz
  rw [Matrix.mul_assoc _ (U : CMatrix A),
    show (U : CMatrix A)*(U : CMatrix A)ᴴ = 1 from U.2.2,Matrix.mul_one,Matrix.zero_mul] at he
  exact he

theorem Pressure.row_kernel (hp : Pressure u Y b) (i : I) :
    kerPart (rowG Y (u.row.mate i)) = kerPart (rowG Y i) := by
  have hx (j) := (nonneg_iff_posSemidef.mp (rowG_pos Y j)).isHermitian
  have h (j) := (ker_fix (hx (u.row.mate j))).mpr
    (hp.row_null j (mul_ker (hx j)))
  have hl := congrArg Matrix.conjTranspose (h (u.row.mate i))
  rw [u.row.flip,Matrix.conjTranspose_mul,(ker_herm (hx i)).eq,
    (ker_herm (hx (u.row.mate i))).eq] at hl
  exact hl.symm.trans (h i)

theorem Pressure.col_kernel (hp : Pressure u.swap (adjBlocks Y) b) (i : I) :
    kerPart (colG Y (u.col.mate i)) = kerPart (colG Y i) := by
  simpa only [rowG,adjBlocks,conjTranspose_conjTranspose,Regulation.swap,colG] using hp.row_kernel i

end StrongAdditivity.IntegralProbe
