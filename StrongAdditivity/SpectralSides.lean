import StrongAdditivity.SpectralBorel
import StrongAdditivity.ExponentialTests

/-! # The positive block and joint terms of the signed spectral difference -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {P : GainMap I → Prop} {F : Average I}
variable {Y D T : I → CMatrix A} {p r : ℝ} {S : GainMap I} {f g : ℝ → ℝ}

def blockSpectrum (Y D : I → CMatrix A) (f : ℝ → ℝ) (S : GainMap I) :=
  ∑ i, S.q i * spectral (Y i) (D i) f

def jointSpectrum (Y D : I → CMatrix A) (f : ℝ → ℝ) (S : GainMap I) :=
  spectral (combine S.K Y) (combine S.K D) f

theorem block_test (P : GainMap I → Prop) (Y D : I → CMatrix A) (f : ℝ → ℝ) :
    Test P (blockSpectrum Y D f) := by
  constructor
  intro U _ _ _ _ B E _ _ _ _ K q ho hb hk hq hp
  apply BoundedTest.of_continuous
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hq).mul continuous_const

namespace Directions
variable (h : Directions P Y D T r p)
include h

theorem joint_test (hf : ExpTest f) : Test P (jointSpectrum Y D f) := by
  constructor
  intro U _ _ _ _ B E _ _ _ _ K q ho hb hk hq hp
  obtain ⟨c,hc,hb'⟩ := hf.bound
  have hr : 0 < r / p^128 := div_pos h.regular (pow_pos h.pos _)
  refine ⟨measurable_spectral (combine_cont hk Y) (combine_cont hk D)
    (fun x => h.weak _ (hp x)) hf.cont,c*(2*(r/p^128)*2),fun x => ?_⟩
  let S : GainMap I := ⟨B,E,K x,q x,ho x,hb x⟩
  let s := Classical.choice (svd_exists (combine S.K Y))
  let Z := combine S.K D
  have hh := s.moment_bound Z (f := f) (g := fun _ => 0)
    (u := fun z => c * Real.exp |z|) (fun z => by simpa only [sub_zero] using hb' z)
  rw [s.moment_const (h.weak S (hp x)),zero_mul,sub_zero,s.moment_scale] at hh
  apply hh.trans
  exact mul_le_mul_of_nonneg_left ((s.moment_abs_exp (h.weak S (hp x)) hr).trans
    (mul_le_mul_of_nonneg_left ((S.combined_mass_le Y).trans h.mass) (by positivity))) hc

theorem block_half (hs : P S) :
    blockSpectrum Y D SVDBasis.halfWeight S ≤ 4*r := by
  obtain ⟨_,hfit⟩ := h.fit S hs
  have hr := h.regular
  calc
    _ ≤ ∑ i, 2*r * hsSq (Y i) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := (Classical.choice (svd_exists (Y i))).half_regular (hfit.d i) hr
      exact (mul_le_of_le_one_left (SVDBasis.moment_nonneg _ _ fun z =>
        (Real.exp_pos (|z|/2)).le) (S.bounded i)).trans hi
    _ = 2*r * tupleMass Y := by
      rw [← Finset.mul_sum,tupleMass_eq]
      simp only [HS_sq]
    _ ≤ 4*r := by linarith only [mul_le_mul_of_nonneg_left h.mass hr.le]

theorem joint_half (hs : P S) :
    jointSpectrum Y D SVDBasis.halfWeight S ≤ 2*(Fintype.card I : ℝ) + 24*r := by
  obtain ⟨_,hz⟩ := h.fit S hs
  exact (hz.cutoff_profile (h.weak S hs) h.regular h.pos h.small h.mass h.close).1

end Directions

end StrongAdditivity.IntegralProbe
