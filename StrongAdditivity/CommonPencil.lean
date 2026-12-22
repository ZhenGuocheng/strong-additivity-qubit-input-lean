import StrongAdditivity.PencilRigidity
import StrongAdditivity.DilationEntropy

/-! # Equality on a line of rectangular matrices with common positive factors -/

noncomputable section
namespace StrongAdditivity.Reflection
open QIT Matrix
open scoped MatrixOrder ComplexOrder
variable {A B D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

variable {X Y : Matrix A B ℂ} {U V : CMatrix D} {a b c : ℝ}

theorem herm_trace_sq {Z : CMatrix A} (h : Z.IsHermitian) :
    (Z^2).trace = (hsSq Z : ℂ) := by
  have ht : star (Z*Zᴴ).trace = (Z*Zᴴ).trace := by rw [← trace_conjTranspose]; simp
  have hr := Complex.conj_eq_iff_re.mp ht
  rw [hsSq,hr,h.eq,sq]

theorem trace_line_sq (X Y : CMatrix A) (z : ℂ) :
    ((pencil X Y z)^2).trace =
      (X^2).trace + z * (X*Y + Y*X).trace + z^2 * (Y^2).trace := by
  simp only [pencil,sq,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    trace_add,trace_smul,smul_eq_mul]
  ring

omit [DecidableEq A] [Fintype A] in
theorem pencil_real (X Y : CMatrix A) (s : ℝ) : pencil X Y s = X + s • Y := by
  rw [pencil,Complex.coe_smul]

theorem balance {M N : CMatrix A} {J K : CMatrix B}
    (hm : M.IsHermitian) (hn : N.IsHermitian) (hj : J.IsHermitian) (hk : K.IsHermitian)
    (h0 : hsSq M = hsSq J) (h1 : hsSq N = hsSq K) (hs : hsSq (M+N) = hsSq (J+K))
    (z : ℂ) : ((pencil M N z)^2).trace = ((pencil J K z)^2).trace := by
  have he : ((pencil M N 1)^2).trace = ((pencil J K 1)^2).trace := by
    simp only [pencil,one_smul,herm_trace_sq (hm.add hn),herm_trace_sq (hj.add hk),hs]
  simp only [trace_line_sq,herm_trace_sq hm,herm_trace_sq hn,herm_trace_sq hj,herm_trace_sq hk,
    h0,h1,one_pow,one_mul] at he ⊢
  linear_combination z * he

def CommonLine (X Y : Matrix A B ℂ) (U V : CMatrix D) (a b c : ℝ) :=
  U.PosSemidef ∧ V.PosSemidef ∧ hsSq X = hsSq U ∧ hsSq Y = hsSq V ∧
  hsSq (X+Y) = hsSq (U+V) ∧ G X - G U = a ∧
  ∀ t : ℝ, G (X + t • Y) - G (U + t • V) ≤ a + t*b + t^2*c

theorem line_eval (X Y : Matrix A B ℂ) (hu : U.PosSemidef) (hv : V.PosSemidef) (t : ℝ) :
    disparity (dil X) (dil Y) (joinMat U U) (joinMat V V) t =
      G (X + t • Y) - G (U + t • V) := by
  have hh : (U + t • V).IsHermitian := hu.isHermitian.add (hv.isHermitian.smul (by simp [IsSelfAdjoint]))
  have h2 : (joinMat (U + t • V) (U + t • V)).IsHermitian := by
    rw [IsHermitian,joinMat,fromBlocks_conjTranspose,hh.eq,conjTranspose_zero]
  have h1 := lift_hermitian (dil_herm (X + t • Y))
  have h3 := lift_hermitian h2
  rw [G_dil] at h1
  rw [G_join] at h3
  rw [disparity,pencil_real,pencil_real,dil_line,join_line]
  linarith

theorem CommonLine.touch (h : CommonLine X Y U V a b c) :
    Touch (dil X) (dil Y) (joinMat U U) (joinMat V V) a b c := by
  obtain ⟨hu,hv,hs,hv',h1,h0,hg⟩ := h
  have h2 := join_pos hu hu
  have h3 := join_pos hv hv
  refine ⟨dil_herm _,dil_herm _,h2,h3,?_,?_,?_⟩
  · apply balance (dil_herm _) (dil_herm _) h2.isHermitian h3.isHermitian
    · rw [sq_dil,sq_join,hs,two_mul]
    · rw [sq_dil,sq_join,hv',two_mul]
    · have he := dil_line X Y 1
      have hj := join_line U V U V 1
      simp only [one_smul] at he hj
      rw [he,hj,sq_dil,sq_join,h1,two_mul]
  · simpa [h0] using line_eval X Y hu hv 0
  · intro t
    rw [line_eval X Y hu hv]
    exact hg t

theorem common_equality (h : CommonLine X Y U V a b c) (h' : CommonLine Y X V U c b a)
    (t : ℝ) : G (X + t • Y) - G (U + t • V) = a + t*b + t^2*c := by
  rw [← line_eval X Y h.1 h.2.1]
  exact line_equality h.touch h'.touch t

end StrongAdditivity.Reflection
