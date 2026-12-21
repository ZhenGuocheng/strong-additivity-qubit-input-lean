import StrongAdditivity.PhaseBase
import StrongAdditivity.BlockCostLine
import StrongAdditivity.HolderDefect

/-! # A phase perturbation at a single position of a block tuple -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Filter Topology
open scoped Kronecker MatrixOrder ComplexOrder

variable {I B E D F : Type} [Fintype I] [DecidableEq I]
    [Fintype D] [Fintype F] (Y : I → Matrix D F ℂ) (i : I) {P : CMatrix F}

def vary (Y : I → Matrix D F ℂ) (i : I) (P : CMatrix F) (t : ℝ) :=
  Y + t • (Pi.single i (phaseDir (Y i) P) : I → Matrix D F ℂ)

omit [Fintype I] [Fintype D] in
@[simp] theorem vary_same (P : CMatrix F) (t : ℝ) :
    vary Y i P t i = Y i + t • phaseDir (Y i) P := by simp [vary]

omit [Fintype I] [Fintype D] in
theorem vary_other (P : CMatrix F) (t : ℝ) {j : I} (hj : j ≠ i) :
    vary Y i P t j = Y j := by simp [vary,Pi.single_eq_of_ne hj]

omit [Fintype I] [Fintype D] in
@[simp] theorem vary_zero (P : CMatrix F) : vary Y i P 0 = Y := by simp [vary]

def phaseMass (Y : I → Matrix D F ℂ) (i : I) (P : CMatrix F) :=
  (P * ((Y i)ᴴ * (Y i)) * P).trace.re

omit [Fintype I] [DecidableEq I] in
theorem phaseMass_eq (hp : P.IsHermitian) : phaseMass Y i P = hsSq (phaseDir (Y i) P) :=
  (phase_trace (Y i) hp).symm

omit [Fintype I] [DecidableEq I] in
theorem phaseMass_nonneg (hp : P.IsHermitian) : 0 ≤ phaseMass Y i P :=
  (phaseMass_eq Y i hp).symm ▸ hsSq_nonneg _

theorem mass_vary (hp : P.IsHermitian) (t : ℝ) :
    tupleMass (vary Y i P t) = tupleMass Y + t^2 * phaseMass Y i P := by
  have he (X : I → Matrix D F ℂ) : tupleMass X = ∑ j, hsSq (X j) := by
    simp only [tupleMass_eq,HS_sq]
  rw [he,he,change_sum i (fun j => hsSq (Y j)) (fun j => hsSq (vary Y i P t j))
    (fun j hj => by rw [vary_other Y i P t hj]),vary_same,phaseMass_eq Y i hp]
  simp only [hsSq, phase_left (Y i) hp,Matrix.trace_add,Complex.add_re,Matrix.trace_smul,
    Complex.smul_re,smul_eq_mul]
  ring

theorem cost_vary {C : CMatrix I} (hc : C.IsHermitian) (hp : P.IsHermitian) (t : ℝ) :
    (blockCost C (vary Y i P t)).re =
      (blockCost C Y).re + 2*t*costPair C Y (Pi.single i (phaseDir (Y i) P)) +
      t^2 * ((C i i).re * phaseMass Y i P) := by
  rw [vary,blockCost_step hc,blockCost_single,phaseMass_eq Y i hp]

variable [DecidableEq D] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

omit [DecidableEq B] [Fintype B] [DecidableEq E] [Fintype E] [Fintype D] [DecidableEq D] in
theorem combine_vary (K : I → Matrix B E ℂ) (P : CMatrix F) (t : ℝ) :
    combine K (vary Y i P t) =
    combine K Y + t • (K i ⊗ₖ phaseDir (Y i) P) := by
  rw [vary,combine_add,combine_smul,combine_single]
  rfl

theorem sum_G_vary (P : CMatrix F) (t : ℝ) :
    ∑ j, G (vary Y i P t j) = ∑ j, G (Y j) +
      (G (Y i + t • phaseDir (Y i) P) - G (Y i)) := by
  rw [change_sum i (fun j => G (Y j)) (fun j => G (vary Y i P t j))
    (fun j hj => by rw [vary_other Y i P t hj]),vary_same]

omit [DecidableEq E] in
theorem objective_phase {C : CMatrix I} (hc : C.IsHermitian) (hp : P.IsHermitian)
    {K : I → Matrix B E ℂ} {a : ℝ} (hk : hsSq (K i) = 1)
    (hy : (Y i * (Y i)ᴴ).PosDef) (ha : 0 < a)
    (hl : (K i * (K i)ᴴ) ⊗ₖ (a • (Y i * (Y i)ᴴ)) ≤ combine K Y * (combine K Y)ᴴ) :
    LowerCurve (fun t => J₀ K C (vary Y i P t))
      ((G (K i) + Real.log a - (C i i).re) * phaseMass Y i P) := by
  have h := (phase_base hp hk hy ha hl).add
    (LowerCurve.quadratic 0 (-((C i i).re * phaseMass Y i P)))
  rw [sub_mul, sub_eq_add_neg]
  apply h.compare
  refine Eventually.of_forall fun t => ?_
  rw [vary_zero]
  simp only [J₀,combine_vary,sum_G_vary,cost_vary Y i hc hp,zero_smul,add_zero]
  exact le_of_eq (by ring)

end StrongAdditivity
