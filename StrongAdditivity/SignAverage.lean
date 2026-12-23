import StrongAdditivity.SignMaps
import StrongAdditivity.IntegralScore

/-! # Exact disintegration and mass of the smoothed objective -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

def smoothLevel (p : ℝ) := clip (cutoff p)

theorem level_eq {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    (smoothLevel p).val = cutoff p := clip_val ⟨(cutoff_pos hp).le,cutoff_small hp hp'⟩

section
def signAverage (u : Regulation I) (p : ℝ) : Average I := fun f =>
  (∑ i, ordered p (signMap (smoothLevel p) u.row i) f) + (∑ i, ordered p (signAdj (smoothLevel p) u.col i) f)

variable {p : ℝ} (u : Regulation I) (Y : I → CMatrix A)

theorem sign_exact (hp : 0 < p) (hp' : p ≤ 1) : Exact (signAverage u p) := by
  unfold signAverage
  apply Exact.add
  · exact Exact.sum Finset.univ (fun i => ordered p (signMap (smoothLevel p) u.row i))
      (fun i => exact_integrate (joint_sign (smoothLevel p) u.row i) (density_integrable hp hp') continuous_clip)
  · exact Exact.sum Finset.univ (fun i => ordered p (signAdj (smoothLevel p) u.col i))
      (fun i => exact_integrate (joint_sign_adj (smoothLevel p) u.col i) (density_integrable hp hp') continuous_clip)

theorem sign_mass (hp : 0 < p) (hp' : p ≤ 1) :
    mass (signAverage u p) = 2 * Fintype.card I * (64 * ((p^2)⁻¹ - 1)) := by
  simp only [mass,signAverage,ordered,integrate,mul_one,density_mass hp hp',
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

end

variable {B E : Type}
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {u : Regulation I} (o : Ordering u) {K : I → Matrix B E ℂ} {C : CMatrix I} {c p : ℝ}
    (hk : OrthogonalMap K (fun _ => 1))
def smoothed (p : ℝ) : Average I := fun f =>
  f (GainMap.full K hk) + u.ε * (signAverage u p f + 4 * probeSum o f)

theorem smoothed_exact (hp : 0 < p) (hp' : p ≤ 1) : Exact (smoothed o hk p) :=
  Exact.add (Exact.point _) (Exact.smul (Exact.add (sign_exact u hp hp')
    (Exact.smul (exact_sum o) 4)) u.ε)

theorem smoothed_mass (hp : 0 < p) (hp' : p ≤ 1) :
    mass (smoothed o hk p) = 1 + u.ε * (2 * Fintype.card I * (64 * ((p^2)⁻¹-1)) +
      4 * ((o.rows.card : ℝ) + o.cols.card)) := by
  change 1 + u.ε * (mass (signAverage u p) + 4 * mass (probeSum o)) = _
  rw [sign_mass u hp hp',sum_mass]

end StrongAdditivity.IntegralProbe
