import StrongAdditivity.ResetMap
import StrongAdditivity.Branches

/-! # The isometry associated with a contraction and a fixed pure reset -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Reset
open scoped MatrixOrder ComplexOrder

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {b : PureVector B} {e : PureVector E}
    {V : Matrix (B × E) A ℂ} {L : Matrix B A ℂ} {U : Matrix E A ℂ}

def defect (L : Matrix B A ℂ) := CFC.sqrt (1 - Lᴴ * L)

def remainder (L : Matrix B A ℂ) : Matrix (Option A) A ℂ :=
  Matrix.of fun i j => match i with
    | none => 0
    | some k => defect L k j

def lift (L : Matrix B A ℂ) (b : PureVector B) : Matrix (B × Option A) A ℂ :=
  Matrix.of fun p i => match p.2 with
    | none => L p.1 i
    | some k => b.amp p.1 * defect L k i

theorem lift_split (L : Matrix B A ℂ) (b : PureVector B) :
    Split (lift L b) b (basisKet none) L (remainder L) := by
  constructor
  · intro i j k
    cases j <;> simp [basisKet,lift,remainder]
  · intro k
    simp [Fintype.sum_option,basisKet,remainder]

omit [DecidableEq B] in
theorem remainder_gram (hl : Lᴴ * L ≤ 1) : (remainder L)ᴴ * remainder L = 1 - Lᴴ * L := by
  have hh : (defect L).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have h : (defect L)ᴴ * defect L = 1 - Lᴴ * L := by
    rw [hh.eq]
    exact CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hl)
  refine Eq.trans ?_ h
  ext i j
  simp [Matrix.mul_apply,Fintype.sum_option,remainder]

/-- Environment consisting of one distinguished line and a copy of the input. -/
def dilation (b : PureVector B) (hl : Lᴴ * L ≤ 1) : ReferenceIsometry A (B × Option A) where
  matrix := lift L b
  isometry := by rw [(lift_split L b).gram,remainder_gram hl,add_sub_cancel]

theorem representation (b : PureVector B) (hl : Lᴴ * L ≤ 1) :
    InCross (dilation b hl).matrix b (basisKet none) ∧
    ∀ X, (dilation b hl).outputChannel.map X = formula L b X := by
  have hh : Split (dilation b hl).matrix b (basisKet none) L (remainder L) := lift_split L b
  exact ⟨hh.support,hh.output⟩

end Reset

end StrongAdditivity
