import StrongAdditivity.FrequencySequence
import StrongAdditivity.SequenceConjugation
import StrongAdditivity.ColumnTransport

/-! # Imaginary powers in the two polar coordinates of a block -/

noncomputable section
namespace StrongAdditivity.Frequency
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem flow_change {D : Type} [Fintype D] [DecidableEq D] (U : BasisU D)
    (L : CMatrix D) (t : ℝ) :
    flow (outFrame U L) t = outFrame U (flow L t) := by
  let V : (CMatrix D)ˣ := ⟨U,star (U : CMatrix D),U.2.2,U.2.1⟩
  have he : (Complex.I * t) • outFrame U L =
      (V : CMatrix D) * ((Complex.I * t) • L) * (↑(V⁻¹) : CMatrix D) := by
    rw [Matrix.mul_smul,Matrix.smul_mul]
    rfl
  rw [flow,he,Matrix.exp_units_conj]
  rfl

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {U L : SeqMat A}

theorem waves_conj (hu : UnitarySeq U) (L : SeqMat A) (τ : ℕ → ℝ) :
    waves (seqConj U L) τ = seqConj U (waves L τ) :=
  funext fun j => flow_change (hu.basis j) _ _

theorem logs_polar (X : SeqMat A) :
    seqLogL X = seqConj (polarSeq X) (seqLogL (seqAdj X)) := by
  have he : X * seqAdj X * polarSeq X = polarSeq X * (seqAdj X * seqAdj (seqAdj X)) := by
    have ha := congrArg seqAdj (polar_cancel X)
    rw [seqAdj_mul,seqAdj_adj,rootSeq_adj] at ha
    rw [seqAdj_adj,← mul_assoc,polar_identity,mul_assoc,mul_assoc,ha,polar_cancel]
  have hh : seqLogL X * polarSeq X = polarSeq X * seqLogL (seqAdj X) := by
    funext j
    exact cfc_intertwines (posSemidef_self_mul_conjTranspose (X j)).isHermitian
      (posSemidef_self_mul_conjTranspose (seqAdj X j)).isHermitian (congrFun he j) Real.log
  rw [seqConj,← hh,mul_assoc,(polar_unit X).right,mul_one]

theorem powers_polar (X : SeqMat A) (τ : ℕ → ℝ) :
    powers X τ = seqConj (polarSeq X) (powers (seqAdj X) τ) := by
  rw [powers,logs_polar,waves_conj (polar_unit _)]
  rfl

theorem col_change (Y X : SeqMat A) (τ : ℕ → ℝ) :
    powers Y τ * (polarSeq Y * seqAdj (polarSeq X)) * powers X (-τ) =
      polarSeq Y * (powers (seqAdj Y) τ * powers (seqAdj X) (-τ)) * seqAdj (polarSeq X) := by
  rw [powers_polar Y,powers_polar X]
  simp only [seqConj,mul_assoc]
  rw [← mul_assoc (seqAdj (polarSeq Y)) (polarSeq Y),(polar_unit Y).left,one_mul,
    ← mul_assoc (seqAdj (polarSeq X)) (polarSeq X),(polar_unit X).left,one_mul]

end StrongAdditivity.Frequency
