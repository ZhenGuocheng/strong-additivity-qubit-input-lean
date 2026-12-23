import StrongAdditivity.CutLog
import StrongAdditivity.LogResidual

/-! # Measurability of logarithmic products and their pairings -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Matrix.Norms.L2Operator
variable {U : Type} [TopologicalSpace U] {A B : Type} [Fintype A] [Fintype B]

/-- For each fixed parameter the approximants agree exactly from some index on. -/
def ContinuousApprox {W : Type} [TopologicalSpace W] (f : U → W) :=
  ∃ g : ℕ → U → W, (∀ n, Continuous (g n)) ∧ ∀ x, ∀ᶠ n in atTop, g n x = f x

namespace ContinuousApprox

theorem measurable [MeasurableSpace U] [BorelSpace U] {f : U → ℝ}
    (h : ContinuousApprox f) : Measurable f := by
  obtain ⟨g,hg,he⟩ := h
  exact measurable_of_tendsto_metrizable (fun n => (hg n).measurable)
    (tendsto_pi_nhds.mpr fun x => tendsto_const_nhds.congr' ((he x).mono fun _ hn => hn.symm))

variable {V W : U → Matrix A B ℂ}

omit [Fintype A] [Fintype B] in
theorem fixed (h : Continuous V) : ContinuousApprox V :=
  ⟨fun _ => V,fun _ => h,fun _ => Eventually.of_forall fun _ => rfl⟩

omit [Fintype A] [Fintype B] in
theorem sub (h : ContinuousApprox V) (h' : ContinuousApprox W) :
    ContinuousApprox (fun x => V x - W x) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨g,hg,hd⟩ := h'
  refine ⟨fun n x => f n x - g n x,fun n => (hf n).sub (hg n),fun x => ?_⟩
  filter_upwards [he x,hd x] with n hn hn'
  rw [hn,hn']

theorem pair (h : ContinuousApprox V) (hw : Continuous W) :
    ContinuousApprox (fun x => ip (W x) (V x)) := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨fun n x => ip (W x) (f n x),fun n => ?_,fun x => ?_⟩
  · exact Complex.continuous_re.comp
      (hw.matrix_conjTranspose.matrix_mul (hf n)).matrix_trace
  filter_upwards [he x] with n hn
  rw [hn]

theorem square (h : ContinuousApprox V) :
    ContinuousApprox (fun x => hsSq (V x)) := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨fun n x => hsSq (f n x),fun n => ?_,fun x => ?_⟩
  · exact Complex.continuous_re.comp
      ((hf n).matrix_mul (hf n).matrix_conjTranspose).matrix_trace
  filter_upwards [he x] with n hn
  rw [hn]

theorem left [DecidableEq A] (hv : Continuous V) (hw : Continuous W) :
    ContinuousApprox (fun x => logLeft (V x) * W x) := by
  refine ⟨fun n x => cfc (cutLog n) (V x * (V x)ᴴ) * W x,fun n => ?_,fun x => ?_⟩
  · exact (continuous_cut_cfc (hv.matrix_mul hv.matrix_conjTranspose)
      (fun _ => (posSemidef_self_mul_conjTranspose _).isHermitian) n).matrix_mul hw
  filter_upwards [log_exact (V x * (V x)ᴴ)] with n hn
  rw [hn,logLeft]

theorem right [DecidableEq B] (hv : Continuous V) (hw : Continuous W) :
    ContinuousApprox (fun x => W x * logRight (V x)) := by
  refine ⟨fun n x => W x * cfc (cutLog n) ((V x)ᴴ * V x),fun n => ?_,fun x => ?_⟩
  · exact hw.matrix_mul (continuous_cut_cfc (hv.matrix_conjTranspose.matrix_mul hv)
      (fun _ => (posSemidef_conjTranspose_mul_self _).isHermitian) n)
  filter_upwards [log_exact ((V x)ᴴ * V x)] with n hn
  rw [hn,logRight]

end ContinuousApprox

end StrongAdditivity.IntegralProbe
