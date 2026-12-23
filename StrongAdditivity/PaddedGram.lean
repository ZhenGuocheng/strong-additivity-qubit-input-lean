import StrongAdditivity.SignGram
import StrongAdditivity.SignMaps

/-! # Recovering concatenation at zero regularization -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
open Set
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable (m : Matching I) (i : I) (Y : I → CMatrix A) (t : Segment)

def origin : Segment := ⟨0,le_rfl,zero_le_one⟩

def scaledPair (X Z : CMatrix A) (t : ℝ) (b : Bool) := if b then √t • Z else X

def signCoeffs (l : ℝ) := slots i (m.mate i) (signSlot l 2 false) (signSlot l (2*√t.val) true)

theorem sign_form (l : Segment) :
    combine (signCoeffs m i t l) Y = signedBlock l (scaledPair (Y i) (Y (m.mate i)) t) := by
  have hd : labelOp (scaledPair (Y i) (Y (m.mate i)) t) =
      spot false 2 ⊗ₖ Y i + spot true (2*√t.val) ⊗ₖ Y (m.mate i) := by
    ext ⟨b,x⟩ ⟨e,y⟩
    cases b <;> cases e <;> simp [scaledPair,spot,labelOp,Complex.real_smul]
  simp only [signCoeffs,combine_slots,signSlot,signedBlock,hd,Matrix.mul_add,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul]

omit [DecidableEq A] in
theorem padded_gram :
    combine (signCoeffs m i t 0) Y * (combine (signCoeffs m i t 0) Y)ᴴ =
      labelOp (fun b : Bool => if b then 0 else rowG Y i + t.val • rowG Y (m.mate i)) := by
  have he : ((√t.val:ℝ) : ℂ)^2 = t.val := by
    exact_mod_cast Real.sq_sqrt t.property.1
  rw [signCoeffs,separate_gram i (m.mate i) (sign_zero _ _ _)]
  ext ⟨b,x⟩ ⟨e,y⟩
  cases b <;> cases e <;> simp [labelOp,signSlot,signFactor,spot,Matrix.mul_apply,Complex.real_smul,rowG]
  rw [← sq ((√t.val:ℝ) : ℂ),he]
  have hf : (Finset.filter (fun b : Bool => b = false) {true,false}).card = 1 := by decide
  simp [hf]

theorem sign_origin : (signMap origin m i t).value Y = (penaltyMap m i t).value Y := by
  have hx := rowG_pos Y i
  have he := rowG_pos Y (m.mate i)
  have hh := nonneg_iff_posSemidef.mp (add_nonneg hx (smul_nonneg t.property.1 he))
  have hd : ∀ b : Bool, (if b then (0:CMatrix A)
      else rowG Y i + t.val • rowG Y (m.mate i)).IsHermitian := by
    intro b
    cases b
    · exact hh.isHermitian
    exact Matrix.isHermitian_zero
  unfold rowG at hh
  change blockGain (signCoeffs m i t 0) (charges i (m.mate i) 1 t) Y =
    blockGain (rowLink i (m.mate i) t) (linkWeights i (m.mate i) t) Y
  rw [blockGain,blockGain,G,G,padded_gram,g_labels _ hd,rowLink_gram _ _ t.property.1,
    g_unit_tensor hh.isHermitian]
  simp only [Fintype.sum_bool,↓reduceIte,g_zero,zero_add,rowG,charges,linkWeights,Bool.false_eq_true]

end StrongAdditivity.IntegralProbe
