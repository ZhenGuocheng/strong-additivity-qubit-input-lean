import StrongAdditivity.FlagUniform
import StrongAdditivity.RegulationSize

/-! # Joint uniform approximation by the continuous regularization -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {o : Ordering u}
    {a c : ℝ}

def totalError (I B : Type) [Fintype I] [Fintype B] (a ε : ℝ) :=
  flagError (Fintype.card (Option I × B)) a + ε * regulationSize I

theorem totalError_limit (I B : Type) [Fintype I] [Fintype B] :
    Tendsto (fun p : ℝ × ℝ => totalError I B p.1 p.2)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 0) := by
  have hx : Tendsto (fun p : ℝ × ℝ => p.1) ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝[>] 0) :=
    tendsto_fst
  have hy : Tendsto (fun p : ℝ × ℝ => p.2) ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 0) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  simpa only [Function.comp_def,zero_mul,add_zero,totalError] using
    ((flagError_limit (Fintype.card (Option I × B))).comp hx).add (hy.mul_const (regulationSize I))

theorem unit_error (o : Ordering u) (hk : OrthogonalMap K (fun _ => 1))
    (ha : 0 ≤ a) (ha' : a ≤ 1) (C : CMatrix I) {Y : I → CMatrix A} (hy : tupleMass Y = 1) :
    |objective o (flagged a K) C Y - J₀ K C Y| ≤ totalError I B a u.ε := by
  rw [totalError,add_comm]
  exact (abs_sub_le _ (J₀ (flagged a K) C Y) _).trans
    (add_le_add (objective_close o _ C hy.le) (hk.flag_uniform ha ha' C hy))

/-- The estimate (close), with arbitrary block size and without normalization. -/
theorem full_error (o : Ordering u) (hk : OrthogonalMap K (fun _ => 1))
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hc : C.IsHermitian) (Y : I → CMatrix A) :
    |objective o (flagged a K) C Y - J₀ K C Y| ≤ totalError I B a u.ε * tupleMass Y := by
  have hs (r : ℝ) :
      |objective o (flagged a K) C (r • Y) - J₀ K C (r • Y)| =
        r^2 * |objective o (flagged a K) C Y - J₀ K C Y| := by
    rw [objective_scale Y r o (hk.flag ha ha') hc,J₀_scale hk hc,← mul_sub,abs_mul,
      abs_of_nonneg (sq_nonneg r)]
  rcases (tupleMass_nonneg Y).eq_or_lt with h|h
  · have he := hs 0
    rw [zero_smul,zero_pow (by decide : 2 ≠ 0),zero_mul] at he
    rw [← h,mul_zero,tupleMass_zero h.symm,he]
  let t := (√(tupleMass Y))⁻¹
  have ht : 0 < t^2 := by unfold t; positivity
  have hm : t^2 * tupleMass Y = 1 := by
    unfold t
    rw [inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']
  have hb := unit_error o hk ha ha' C ((tupleMass_scale Y t).trans hm)
  rw [hs] at hb
  apply le_of_mul_le_mul_left _ ht
  rwa [mul_left_comm (t^2) (totalError _ _ _ _),hm,mul_one]

end StrongAdditivity.IntegralProbe
