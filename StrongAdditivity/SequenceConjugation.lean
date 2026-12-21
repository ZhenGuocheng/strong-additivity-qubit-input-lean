import StrongAdditivity.PolarSequence
import StrongAdditivity.ExponentialStep
import StrongAdditivity.CfcIntertwine

/-! # Unitary covariance of the logarithmic bound and exponential -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {U V X Y : SeqMat A} {s : DecayScale}

def seqConj (U X : SeqMat A) := U * X * seqAdj U

omit [∀ j, DecidableEq (A j)] in
theorem seqConj_adj (U X : SeqMat A) : seqAdj (seqConj U X) = seqConj U (seqAdj X) := by
  rw [seqConj,seqAdj_mul,seqAdj_mul,seqAdj_adj,seqConj,mul_assoc]

@[simp] theorem seqConj_one (X : SeqMat A) : seqConj 1 X = X := by
  rw [seqConj,one_mul,show seqAdj (1 : SeqMat A) = 1 from funext fun j => Matrix.conjTranspose_one,mul_one]

omit [∀ j, DecidableEq (A j)] in
theorem seqConj_comp (U V X : SeqMat A) : seqConj U (seqConj V X) = seqConj (U*V) X := by
  simp only [seqConj,seqAdj_mul,mul_assoc]

theorem UnitarySeq.conj_mul (h : UnitarySeq U) (X Y : SeqMat A) :
    seqConj U (X*Y) = seqConj U X * seqConj U Y := by
  simp only [seqConj,mul_assoc]
  rw [← mul_assoc (seqAdj U) U,h.left,one_mul]

theorem DecayScale.Near.conj (he : s.Near X Y) (h : UnitarySeq U) :
    s.Near (seqConj U X) (seqConj U Y) :=
  (he.left (h.poly _)).right (h.adj.poly _)

def UnitarySeq.basis (h : UnitarySeq U) (j : ℕ) : BasisU (A j) :=
  ⟨U j, congrFun h.left j, congrFun h.right j⟩

theorem LogBound.conj (hx : LogBound s X) (h : UnitarySeq U) :
    LogBound s (seqConj U X) := by
  constructor
  · rw [seqConj_adj,hx.self]
  · intro j
    change ‖outFrame (h.basis j) (X j)‖ ≤ _
    rw [norm_outFrame]
    exact hx.bound j

theorem LogBound.exp_conj (hx : LogBound s X) (h : UnitarySeq U) :
    expStep (seqConj U X) = seqConj U (expStep X) := by
  have hm : seqConj U X * U = U * X := by rw [seqConj,mul_assoc,h.left,mul_one]
  have he : expStep (seqConj U X) * U = U * expStep X := funext fun j =>
    cfc_intertwines (X := seqConj U X j) (Y := X j) (M := U j)
      (congrFun (hx.conj h).self j) (congrFun hx.self j) (congrFun hm j)
      (fun z => Real.exp (1*z/2))
  change _ = U * expStep X * seqAdj U
  rw [← he,mul_assoc,h.right,mul_one]

end StrongAdditivity
