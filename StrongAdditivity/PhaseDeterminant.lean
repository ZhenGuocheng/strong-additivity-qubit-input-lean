import StrongAdditivity.LogDeterminant
import StrongAdditivity.PhasePositive

/-! # The alternating phase minimizes entropy by the log-determinant comparison -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {X Y : CMatrix (Fin 3)} {i j : Fin 3}

theorem shift_limit (hx : X.IsHermitian) :
    Tendsto (fun ε : ℝ => g (X + ε • (1 : CMatrix (Fin 3)))) (𝓝[>] 0) (𝓝 (g X)) := by
  have hd := hermitian_frame hx
  have h (r : ℝ) : inFrame hx.eigenvectorUnitary (X + r • (1 : CMatrix (Fin 3))) =
      realDiag (fun i => hx.eigenvalues i + r) := by
    rw [inFrame_add,hd,inFrame_smul,inFrame_one]
    ext i j
    by_cases he : i = j <;> simp [he,realDiag,Complex.real_smul]
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simp only [g,diag_trace (frame_cfc hd phi),fun ε => diag_trace (frame_cfc (h ε) phi)]
  apply tendsto_finsetSum
  intro i _
  have hp : Continuous phi := Real.continuous_mul_log
  simpa only [Function.comp_def,add_zero] using
    (hp.tendsto _).comp (ht.const_add (hx.eigenvalues i))

namespace OffDiagonal
variable (h : OffDiagonal X Y)
include h

theorem gain (hx : X.PosDef) : g Y ≤ g X := by
  have hx' := hx.posSemidef.nonneg
  have hy' := (h.positive hx).posSemidef.nonneg
  have he := (det_ratio hx' hy' (congrArg Complex.re h.trace_eq)).2
  rw [← sub_nonneg,he]
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  exact Real.log_nonneg ((le_div_iff₀ (det_shift_pos hx' ht)).mpr
    (by rw [one_mul]; exact (h.shift t).det_le))

theorem gain_psd (hx : 0 ≤ X) : g Y ≤ g X := by
  apply le_of_tendsto_of_tendsto (shift_limit h.right) (shift_limit h.left)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (h.shift t).gain (PosDef.posSemidef_add (nonneg_iff_posSemidef.mp hx)
    (PosDef.one.smul (show 0 < t from ht)))

end OffDiagonal

end Six

end StrongAdditivity
