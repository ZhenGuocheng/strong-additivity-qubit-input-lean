import StrongAdditivity.SpreadObjective
import StrongAdditivity.LabelIsometry

/-! # Pinching the two label blocks and the entropy price of a binary mixture -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {A : Type} [Fintype A] [DecidableEq A]

theorem g_labels {B : Type} [Fintype B] [DecidableEq B] (M : B → CMatrix A)
    (h : ∀ i, (M i).IsHermitian) : g (labelOp M) = ∑ i, g (M i) := by
  let V := fun i => ((h i).eigenvectorUnitary : CMatrix A)
  let d := fun x : B × A => (h x.1).eigenvalues x.2
  have hu := labelOp_isometry (M := V) (fun i => (h i).eigenvectorUnitary.2.1)
  let U : BasisU (B × A) := ⟨labelOp V,Unitary.mem_iff.mpr ⟨hu,mul_eq_one_comm.mp hu⟩⟩
  have hd : inFrame U (labelOp M) = realDiag d := by
    change (labelOp V)ᴴ * labelOp M * labelOp V = _
    rw [labelOp_adj,labelOp_mul,labelOp_mul]
    have he (i) : (V i)ᴴ * M i * V i = realDiag (h i).eigenvalues := hermitian_frame (h i)
    simp_rw [he]
    ext ⟨b,x⟩ ⟨c,y⟩
    by_cases hh : b = c <;> simp [labelOp,realDiag,d,hh,Matrix.diagonal_apply]
  rw [g,← inFrame_trace U,frame_cfc hd,realDiag,Matrix.trace_diagonal,Complex.re_sum,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => (g_spectral (h i)).symm

def flipSign (A : Type) [DecidableEq A] : CMatrix (Bool × A) :=
  realDiag fun x => if x.1 then -1 else 1

omit [Fintype A] in
theorem flip_herm : (flipSign A)ᴴ = flipSign A := realDiag_adjoint _

theorem flip_sq : flipSign A * flipSign A = 1 := by
  rw [flipSign,realDiag_mul,← realDiag_one (Bool × A)]
  congr 1
  funext i
  split <;> norm_num

def pinch (X : CMatrix (Bool × A)) :=
  (1/2:ℝ) • (X + flipSign A * X * (flipSign A)ᴴ)

theorem pinch_blocks (X : CMatrix (Bool × A)) :
    pinch X = labelOp (fun b => Matrix.of fun i j => X (b,i) (b,j)) := by
  ext ⟨b,i⟩ ⟨c,j⟩
  rw [pinch,flip_herm]
  cases b <;> cases c <;> simp [flipSign,labelOp,realDiag,Complex.real_smul] <;> ring

theorem pinch_entropy {X : CMatrix (Bool × A)} (hx : 0 ≤ X) :
    g (pinch X) ≤ g X ∧ g X ≤ g (pinch X) + Real.log 2 * X.trace.re := by
  let S := flipSign A
  let V : ReferenceIsometry (Bool × A) (Bool × A) := ⟨S,by rw [show S = flipSign A by rfl,
    flip_herm,flip_sq]⟩
  have hg : g (S*X*Sᴴ) = g X := g_congruent hx V
  have ht : (S*X*Sᴴ).trace = X.trace := by
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,show Sᴴ*S = 1 from V.isometry,Matrix.one_mul]
  have hh := conj_mono' hx S
  rw [Matrix.mul_zero,Matrix.zero_mul] at hh
  have hm := g_convex hx hh (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (show pinch X = _ by rw [pinch,smul_add])
  have hn := mixGain_nonneg hx hh
  have he := g_scale (nonneg_iff_posSemidef.mp (add_nonneg hx hh)).isHermitian (1/2)
  rw [Matrix.trace_add,ht,Complex.add_re,phi,one_div,Real.log_inv] at he
  unfold mixGain at hn
  refine ⟨by linarith,?_⟩
  change _ ≤ g ((1/2:ℝ) • (X + S*X*Sᴴ)) + _
  rw [one_div (2:ℝ)]
  linarith

end StrongAdditivity.IntegralProbe
