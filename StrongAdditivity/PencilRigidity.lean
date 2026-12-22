import StrongAdditivity.RealContact
import StrongAdditivity.BoundaryEquality

/-! # Rigidity of an entropy comparison on a real line -/

noncomputable section
namespace StrongAdditivity.Reflection
open Polynomial Matrix Filter Topology
open scoped Matrix.Norms.Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open Complex
open scoped ComplexOrder
variable {κ : Type} [Fintype κ] [DecidableEq κ]
    {A B : Matrix ι ι ℂ} {C D : Matrix κ κ ℂ} {k m n : ℝ}

def defectLine (A B : Matrix ι ι ℂ) (C D : Matrix κ κ ℂ) (k m n : ℝ) (z : ℂ) :=
  disparity A B C D z - (tariff k m n z).re

theorem diff_tariff (z : ℂ) : DifferentiableAt ℂ (tariff k m n) z := by
  unfold tariff
  fun_prop

theorem Touch.normal (h : Touch A B C D k m n) :
    FlatNormal (defectLine A B C D k m n) := by
  obtain ⟨P⟩ := trace_model h.left h.right
  obtain ⟨Q⟩ := trace_model h.first.isHermitian h.second.isHermitian
  intro ε he
  have ht : Tendsto (fun y : ℝ => (y : ℂ)*I) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun y : ℝ => (y : ℂ)*I) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  filter_upwards [ht.eventually P.near,ht.eventually Q.near,
    ht.eventually (err_small (P.c + Q.c + |n|) he),self_mem_nhdsWithin] with y hp hq hu hy
  have hy' : 0 < y := hy
  have h1 := hp.1
  have h2 := hq.2 h.first h.second (by simpa using hy'.le)
  have hv : y^2 ≤ logError ((y : ℂ)*I) := by
    simpa [abs_of_pos hy'] using logError_ge ((y : ℂ)*I)
  rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hy'] at hu
  rw [defectLine,h.split,tariff_re]
  simp only [sq,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im] at h1 h2 ⊢
  linarith only [h1,h2,hu,h.const_eq P Q,mul_le_mul_of_nonneg_left hv (abs_nonneg n),
    mul_le_mul_of_nonneg_right (neg_le_abs n) (sq_nonneg y)]

omit [DecidableEq ι] [Fintype ι] in
theorem scaled_pencil (A B : Matrix ι ι ℂ) {z w : ℂ} (h : z*w = 1) :
    z • pencil B A w = pencil A B z := by
  rw [pencil,pencil,smul_add,smul_smul,h,one_smul,add_comm]

theorem Touch.growth (h : Touch B A D C n m k) : LogGrowth (defectLine A B C D k m n) := by
  obtain ⟨P⟩ := trace_model h.left h.right
  obtain ⟨Q⟩ := trace_model h.first.isHermitian h.second.isHermitian
  refine ⟨P.c + Q.c + |k|,add_nonneg (add_nonneg P.hc Q.hc) (abs_nonneg _),?_⟩
  filter_upwards [P.far,Q.far] with w hp hq
  intro z hz hi
  have he : disparity A B C D z = centered B A w z - centered D C w z := by
    rw [centered,centered,center_sum,center_sum,h.same,scaled_pencil _ _ hz,
      scaled_pencil _ _ hz,disparity]
    ring
  rw [defectLine,he,tariff_re,← h.const_eq P Q,← h.slope P Q]
  linarith only [(abs_le.mp (hp z hz hi)).2,(abs_le.mp (hq z hz hi)).1,neg_le_abs k,
    mul_nonneg (abs_nonneg k) (abs_nonneg (Real.log ‖z‖))]

theorem Touch.compare (h : Touch A B C D k m n) :
    OnBoundary (defectLine A B C D k m n) := by
  intro S hs hu b hb p hp
  have hd : ∀ z ∈ S, DifferentiableAt ℂ (fun z => b z - tariff k m n z) z :=
    fun z hz => (hb z hz).sub (diff_tariff _)
  obtain ⟨z,hz,he,hle⟩ := pencil_max A B h.first.isHermitian h.second hs hu hd hp
  refine ⟨z,hz,he,?_⟩
  rw [sub_re,sub_re] at hle
  unfold defectLine
  linarith

/-- The contact propagates to the entire real line, including unit relative weight. -/
theorem line_equality (h : Touch A B C D k m n) (hr : Touch B A D C n m k) (t : ℝ) :
    disparity A B C D t = k + t*m + t^2*n := by
  have hc : Continuous (defectLine A B C D k m n) :=
    (cont_disparity _ _ _ _).sub (continuous_re.comp
      (show Differentiable ℂ (tariff k m n) from diff_tariff).continuous)
  have he (s : ℝ) : defectLine A B C D k m n s =
      disparity A B C D s - (k + s*m + s^2*n) := by
    rw [defectLine,tariff_re,ofReal_re,← ofReal_pow,ofReal_re]
  have hb : ∀ s : ℝ, defectLine A B C D k m n s ≤ 0 := fun s =>
    (he s).trans_le (sub_nonpos.mpr (h.bound s))
  have h0 : defectLine A B C D k m n 0 = 0 := by simpa [h.contact] using he 0
  exact sub_eq_zero.mp ((he t).symm.trans
    (half_plane_equality hc h.compare hr.growth hb h.normal h0 t))

end StrongAdditivity.Reflection
