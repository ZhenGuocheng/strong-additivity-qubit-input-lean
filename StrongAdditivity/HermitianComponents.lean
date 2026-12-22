import StrongAdditivity.ControlledAction

/-! # The real and imaginary parts of the compressed polar unitary -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Filter DecayScale
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y H G Z V D : SeqMat A}
variable {a b : ℂ}

def component (a : ℂ) (X : SeqMat A) := a • X + star a • seqAdj X

def partCoeff : Bool → ℂ
  | true => (2:ℂ)⁻¹
  | false => -Complex.I * (2:ℂ)⁻¹

omit [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] in
theorem component_self (a : ℂ) (X : SeqMat A) : seqAdj (component a X) = component a X := by
  funext j
  simp only [component,seqAdj,Pi.add_apply,Pi.smul_apply,Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_conjTranspose,star_star,add_comm]

omit [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] in
theorem assemble (X : SeqMat A) :
    component (partCoeff true) X + Complex.I • component (partCoeff false) X = X := by
  rw [component,component,smul_add,smul_smul,smul_smul,add_add_add_comm,← add_smul,← add_smul]
  have he : partCoeff true + Complex.I * partCoeff false = 1 := by
    simp only [partCoeff,← mul_assoc,mul_neg,Complex.I_mul_I]
    norm_num
  have hf : star (partCoeff true) + Complex.I * star (partCoeff false) = 0 := by
    simp only [partCoeff,Complex.star_def,map_mul,map_neg,map_inv₀,map_ofNat,Complex.conj_I,
      neg_neg,← mul_assoc,Complex.I_mul_I]
    ring
  rw [he,hf,one_smul,zero_smul,add_zero]

theorem component_poly (h : s.Poly X) (a : ℂ) : s.Poly (component a X) :=
  (h.smul a).add (h.adj.smul _)

theorem component_commute (hd : seqAdj D = D) (he : D*X = X*D) (a : ℂ) :
    D * component a X = component a X * D := by
  have hh := congrArg seqAdj he
  rw [seqAdj_mul,seqAdj_mul,hd] at hh
  rw [component,mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,he,hh]

theorem component_pair (h : s.WComm D X Y) (k : s.WComm D X (seqAdj Y)) (a : ℂ) :
    s.WComm D X (component a Y) :=
  ((h.symm.smul a).add (k.symm.smul _)).symm

theorem component_normal (h : s.WComm D X (seqAdj X)) (a b : ℂ) :
    s.WComm D (component a X) (component b X) := by
  have he : s.WComm D X X := Near.refl _ _
  have hf : s.WComm D (seqAdj X) (seqAdj X) := Near.refl _ _
  exact component_pair (component_pair he h a).symm (component_pair h.symm hf a).symm b

end StrongAdditivity
