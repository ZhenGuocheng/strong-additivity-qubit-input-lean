import StrongAdditivity.BlockForm
import StrongAdditivity.Cycle

/-! # Perturbing only the zero blocks of a normalized tuple -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {D F : Type} [Fintype D] [Fintype F]

def masses (Y : Slot → Matrix D F ℂ) := fun i => ip (Y i) (Y i)

theorem masses_continuous : Continuous (masses (D := D) (F := F)) := by
  unfold masses ip hsInner
  exact continuous_pi fun i =>
    Complex.continuous_re.comp (((continuous_apply i).matrix_conjTranspose.matrix_mul
      (continuous_apply i)).matrix_trace)

theorem masses_scale (Y : Slot → Matrix D F ℂ) (r : ℝ) (i : Slot) :
    masses (r • Y) i = r^2 * masses Y i := by
  simp only [masses,Pi.smul_apply,ip_self,HS_smul,mul_pow,sq_abs]

theorem mass_sum (Y : Slot → Matrix D F ℂ) : (∑ i, masses Y i) = tupleMass Y := rfl

theorem masses_pos {Y : Slot → Matrix D F ℂ} {i : Slot} (hi : Y i ≠ 0) :
    0 < masses Y i := by
  rw [masses,ip_self]
  exact sq_pos_of_ne_zero (mt (HS_zero_iff _).mp hi)

theorem has_block {Y : Slot → Matrix D F ℂ} (h : tupleMass Y = 1) : ∃ i, Y i ≠ 0 := by
  by_contra! h0
  have hz : tupleMass Y = 0 := by simp [tupleMass_eq,h0]
  exact one_ne_zero (h.symm.trans hz)

open Classical in
def fill (Y : Slot → Matrix D F ℂ) (W : Matrix D F ℂ) (t : ℝ) :=
  fun i => if Y i = 0 then t • W else Y i

theorem fill_zero (Y : Slot → Matrix D F ℂ) (W : Matrix D F ℂ) : fill Y W 0 = Y := by
  funext i
  simp only [fill,zero_smul]
  split <;> simp_all

theorem fill_continuous (Y : Slot → Matrix D F ℂ) (W : Matrix D F ℂ) :
    Continuous (fill Y W) := by
  apply continuous_pi
  intro i
  by_cases h : Y i = 0
  · simp only [fill,h,ite_true]
    exact continuous_id.smul continuous_const
  · simp only [fill,h,ite_false]
    exact continuous_const

theorem fill_positive (Y : Slot → Matrix D F ℂ) {W : Matrix D F ℂ} (hw : W ≠ 0)
    {t : ℝ} (ht : 0 < t) (i : Slot) : 0 < masses (fill Y W t) i := by
  apply masses_pos
  rw [fill]
  split
  · exact smul_ne_zero ht.ne' hw
  · assumption

end Six

end StrongAdditivity
