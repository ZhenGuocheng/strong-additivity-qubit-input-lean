import StrongAdditivity.RootWeight
import StrongAdditivity.PolarFloor
import StrongAdditivity.LinkInverse

/-! # Polar coordinates and unitary sequences -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {U V : SeqMat A}

structure UnitarySeq (U : SeqMat A) : Prop where
  left : seqAdj U * U = 1
  right : U * seqAdj U = 1

theorem UnitarySeq.one (A : ℕ → Type) [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] :
    UnitarySeq (1 : SeqMat A) := by
  have he : seqAdj (1 : SeqMat A) = 1 := funext fun j => Matrix.conjTranspose_one
  constructor <;> rw [he,one_mul]

theorem UnitarySeq.adj (h : UnitarySeq U) : UnitarySeq (seqAdj U) := by
  constructor
  · rw [seqAdj_adj,h.right]
  · rw [seqAdj_adj,h.left]

theorem UnitarySeq.mul (h : UnitarySeq U) (g : UnitarySeq V) : UnitarySeq (U*V) := by
  constructor
  · rw [seqAdj_mul,mul_assoc,← mul_assoc (seqAdj U),h.left,one_mul,g.left]
  · rw [seqAdj_mul,mul_assoc,← mul_assoc V,g.right,one_mul,h.right]

theorem UnitarySeq.poly (h : UnitarySeq U) (s : DecayScale) : s.Poly U := by
  apply (DecayScale.Moderate.const s 1).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (norm_nonneg _),← Real.sqrt_one]
  exact gram_norm_le zero_le_one (by rw [one_smul]; exact (congrFun h.left j).le)

def polarSeq (X : SeqMat A) : SeqMat A :=
  fun j => ((polar_form (X j)).choose : CMatrix (A j))

theorem polar_unit (X : SeqMat A) : UnitarySeq (polarSeq X) :=
  ⟨funext fun j => (polar_form (X j)).choose.2.1,
   funext fun j => (polar_form (X j)).choose.2.2⟩

theorem polar_left (X : SeqMat A) : rootSeq X * polarSeq X = X :=
  funext fun j => (polar_form (X j)).choose_spec.symm

theorem polar_right_seq (X : SeqMat A) : polarSeq X * rootSeq (seqAdj X) = X := by
  have hu := polar_unit X
  have he : seqAdj (polarSeq X) * (rootSeq X * polarSeq X) = rootSeq (seqAdj X) := by
    funext j
    let W := polarSeq X j
    let H := leftRoot (X j)
    have hh : H * W = X j := congrFun (polar_left X) j
    have hr : W * Wᴴ = 1 := congrFun hu.right j
    have hp : 0 ≤ Wᴴ * (H * W) := by
      rw [← Matrix.mul_assoc]
      exact ((nonneg_iff_posSemidef.mp (show 0 ≤ H from CFC.sqrt_nonneg _)).conjTranspose_mul_mul_same W).nonneg
    have hb : (X j)ᴴ * X j = Wᴴ * (H * W) * (Wᴴ * (H * W)) := by
      rw [← hh,Matrix.conjTranspose_mul,show Hᴴ = H from (leftRoot_herm _).eq]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc W Wᴴ,hr,one_mul]
    change Wᴴ * (H * W) = CFC.sqrt ((X j)ᴴ * (X j)ᴴᴴ)
    rw [Matrix.conjTranspose_conjTranspose,hb,CFC.sqrt_mul_self _ hp]
  rw [← he,← mul_assoc,hu.right,one_mul,polar_left]

end StrongAdditivity
