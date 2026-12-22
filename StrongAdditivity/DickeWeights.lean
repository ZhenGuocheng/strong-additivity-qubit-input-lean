import StrongAdditivity.WeightAmplitudes

/-! # Probabilities of the two contributions to each two-qubit weight -/

noncomputable section
namespace StrongAdditivity.RankThree
open QIT Matrix
open scoped ComplexOrder

def weightIndex (i : Tri) (b : Q) : E := if b = 0 then i.castSucc else i.succ

def contribution (i : Tri) (b : Q) : ℝ :=
  if b = 0 then (3-(i.val:ℝ))/12 else ((i.val:ℝ)+1)/12

def factor (i : Tri) (b : Q) : ℂ :=
  if b = 0 then ![1,2*invRoot 2*invRoot 3,invRoot 3] i
  else ![invRoot 3,2*invRoot 2*invRoot 3,1] i

set_option maxHeartbeats 1100000 in
theorem weight_vector (i : Tri) (b : Q) :
    slice (columnKet U (weightIndex i b)) b = factor i b • (columnKet W i).amp := by
  funext ⟨d,f⟩
  rw [slice,column_amp,U_entry,Pi.smul_apply,smul_eq_mul,column_amp,W_entry]
  fin_cases i <;> fin_cases b <;> fin_cases d <;> fin_cases f <;>
    norm_num [weightIndex,amp3,wt,factor,rightBasis] <;> ring_nf <;> norm_num [invRoot_sq] <;> ring

theorem factor_sq (i : Tri) (b : Q) :
    (1/4:ℂ) * factor i b * star (factor i b) = (contribution i b : ℂ) := by
  fin_cases i <;> fin_cases b <;>
    norm_num [factor,contribution,star_mul',map_ofNat] <;> ring_nf <;>
    norm_num [invRoot_sq]

theorem weight_term (i : Tri) (b : Q) :
    (1/4:ℂ) • rankOneMatrix (slice (columnKet U (weightIndex i b)) b) =
      contribution i b • (columnKet W i).state.matrix := by
  rw [weight_vector]
  ext x y
  simp only [Matrix.smul_apply,smul_eq_mul,rankOneMatrix_apply,Pi.smul_apply,
    PureVector.state_matrix_apply,Complex.real_smul,star_mul',← factor_sq]
  ring

theorem sum_contributions (i : Tri) :
    contribution i 0 = (3-(i.val:ℝ))/12 ∧ contribution i 1 = ((i.val:ℝ)+1)/12 ∧
    contribution i 0 + contribution i 1 = 1/3 := by
  simp [contribution]
  ring

theorem no_other_term (j : E) (b : Q) (h : ∀ i : Tri, weightIndex i b ≠ j) :
    slice (columnKet U j) b = 0 := by
  funext ⟨d,f⟩
  rw [slice,column_amp,U_entry]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  fin_cases b <;> fin_cases j <;> simp_all [weightIndex,amp3,wt]
  omega

end StrongAdditivity.RankThree
