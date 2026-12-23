import StrongAdditivity.TrialIntegrand
import StrongAdditivity.TrialHessian

/-! # Integrated trial kernel with singular-value multiplicities -/

noncomputable section
namespace StrongAdditivity.Shear
open QIT Matrix
open MeasureTheory Filter Topology Set
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A] {Z X Y : CMatrix A}
    {d : A → ℝ} {x y s t r b h z : ℝ}

def profile (d : A → ℝ) (Z : CMatrix A) (b z : ℝ) :=
  ∑ i, ∑ j, integrand ((d i)^2) (b^2*(d j)^2) z * Complex.normSq (Z i j)

def coefficient (d : A → ℝ) (Z : CMatrix A) (b : ℝ) :=
  ∑ i, ∑ j, dslope phi (b^2*(d j)^2) ((d i)^2) * Complex.normSq (Z i j)

def fourth (d : A → ℝ) (b z : ℝ) := ∑ j, major b ((d j)^2) z

omit [DecidableEq A] in
theorem integrate_profile (hd : ∀ i, 0 < d i) (Z : CMatrix A) (hb : 0 < b) :
    IntegrableOn (profile d Z b) (Ioi 0) ∧
      (∫ z in Ioi 0, profile d Z b z) = coefficient d Z b := by
  let f (i j : A) (z : ℝ) :=
    integrand ((d i)^2) (b^2*(d j)^2) z * Complex.normSq (Z i j)
  have hi (i j) : IntegrableOn (f i j) (Ioi 0) :=
    (integrate_entry (sq_pos_of_pos (hd i)) (mul_pos (sq_pos_of_pos hb)
      (sq_pos_of_pos (hd j)))).1.mul_const _
  have hs (i) : IntegrableOn (fun z => ∑ j, f i j z) (Ioi 0) :=
    integrable_finsetSum _ fun j _ => hi i j
  refine ⟨integrable_finsetSum _ (fun i _ => hs i),?_⟩
  change (∫ z in Ioi 0, ∑ i, ∑ j, f i j z) = _
  rw [integral_finsetSum _ (fun i _ => hs i),coefficient]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold f
  rw [integral_mul_const,entry_coefficient (sq_pos_of_pos (hd i))
    (mul_pos (sq_pos_of_pos hb) (sq_pos_of_pos (hd j)))]

omit [DecidableEq A] in
theorem integrate_fourth (hd : ∀ i, 0 < d i) (hb : 0 < b) :
    IntegrableOn (fourth d b) (Ioi 0) ∧
      (∫ z in Ioi 0, fourth d b z) = (∑ j, (d j)^2)/b^2 := by
  have hi (j : A) (_ : j ∈ Finset.univ) := (integrate_major hb (sq_pos_of_pos (hd j))).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold fourth
  rw [integral_finsetSum _ hi,Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => (integrate_major hb (sq_pos_of_pos (hd j))).2

end StrongAdditivity.Shear
