import StrongAdditivity.Frame
import StrongAdditivity.MatrixSlope

/-! # Divided differences of matrix functions

The base eigenbasis stays fixed when the matrix varies. A columnwise
factorization of the difference quotient handles repeated eigenvalues.
-/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A]

theorem cfc_remainder {Y : CMatrix A} (h : Y.IsHermitian) (f : ℝ → ℝ) (a : ℝ) :
    cfc f Y - algebraMap ℝ (CMatrix A) (f a) =
      cfc (dslope f a) Y * (Y - algebraMap ℝ (CMatrix A) a) := by
  have hc (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ Y) := by
    rw [h.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).continuousOn _
  have he : (fun z => f z - f a) = (fun z => dslope f a z * (id z - a)) := by
    funext z
    rw [mul_comm]
    exact (sub_smul_dslope f a z).symm
  calc
    _ = cfc (fun z => f z - f a) Y := by
      rw [cfc_sub f (fun _ => f a) Y (hc _) (hc _), cfc_const _ _ h.isSelfAdjoint]
    _ = _ := by
      rw [he, cfc_mul _ _ _ (hc _) (hc _), cfc_sub id (fun _ => a) _ (hc _) (hc _),
        cfc_id ℝ _ h.isSelfAdjoint, cfc_const _ _ h.isSelfAdjoint]

theorem frame_remainder {X Y : CMatrix A} {U : BasisU A} {d : A → ℝ}
    (h : Y.IsHermitian) (hs : inFrame U X = realDiag d) (f : ℝ → ℝ) (i j : A) :
    inFrame U (cfc f Y - cfc f X) i j =
      inFrame U (cfc (dslope f (d j)) Y * (Y - X)) i j := by
  have he := congrArg (fun Z => inFrame U Z i j) (cfc_remainder h f (d j))
  simp only [inFrame_sub, inFrame_mul, inFrame_scalar, frame_cfc hs, hs, Matrix.mul_sub,
    Matrix.sub_apply, realDiag, Matrix.mul_diagonal, Matrix.diagonal_apply] at he ⊢
  by_cases hij : i = j
  · subst i
    exact he
  · simpa only [hij, ↓reduceIte] using he

def matrixDifferential (f : ℝ → ℝ) (U : BasisU A) (d : A → ℝ) (D : CMatrix A) : CMatrix A :=
  outFrame U (Matrix.of fun i j => Complex.ofReal (dslope f (d j) (d i)) * inFrame U D i j)

theorem differential_entry (f : ℝ → ℝ) (U : BasisU A) (d : A → ℝ) (D : CMatrix A) (i j : A) :
    inFrame U (matrixDifferential f U d D) i j =
      Complex.ofReal (dslope f (d j) (d i)) * inFrame U D i j := by
  rw [matrixDifferential, in_out_frame]
  rfl

theorem tendsto_inFrame {T : Type} {l : Filter T} {M : T → CMatrix A} {X : CMatrix A}
    (h : Tendsto M l (𝓝 X)) (U : BasisU A) :
    Tendsto (fun y => inFrame U (M y)) l (𝓝 (inFrame U X)) :=
  (tendsto_const_nhds.mul h).mul tendsto_const_nhds

theorem tendsto_outFrame {T : Type} {l : Filter T} {M : T → CMatrix A} {X : CMatrix A}
    (h : Tendsto M l (𝓝 X)) (U : BasisU A) :
    Tendsto (fun y => outFrame U (M y)) l (𝓝 (outFrame U X)) :=
  (tendsto_const_nhds.mul h).mul tendsto_const_nhds

theorem deriv_cfc_positive {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Set.Ioi 0))
    {M : ℝ → CMatrix A} {x : ℝ} {D : CMatrix A} (hD : HasDerivAt M D x)
    (hp : (M x).PosDef) (hh : ∀ᶠ y in 𝓝 x, (M y).IsHermitian)
    {U : BasisU A} {d : A → ℝ} (hs : inFrame U (M x) = realDiag d) (hd : ∀ i, 0 < d i) :
    HasDerivAt (fun y => cfc f (M y)) (matrixDifferential f U d D) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have ht : Tendsto (fun y => inFrame U (slope (fun z => cfc f (M z)) x y))
      (𝓝[≠] x) (𝓝 (inFrame U (matrixDifferential f U d D))) := by
    apply matrixLimit_iff.mpr
    intro i j
    have hn := Ioi_mem_nhds (hd j)
    have hc : ContinuousOn (dslope f (d j)) (Set.Ioi 0) :=
      (continuousOn_dslope hn).mpr ⟨hf.continuousOn, hf.differentiableAt hn⟩
    have ha := cfc_cont_pos hc hD.continuousAt hp hh
    have hb := matrixLimit_iff.mp (tendsto_inFrame
      ((ha.tendsto.mono_left nhdsWithin_le_nhds).mul
        (hasDerivAt_iff_tendsto_slope.mp hD)) U) i j
    have he : inFrame U (cfc (dslope f (d j)) (M x) * D) i j =
        inFrame U (matrixDifferential f U d D) i j := by
      rw [inFrame_mul, frame_cfc hs, realDiag, Matrix.diagonal_mul, differential_entry]
    rw [← he]
    refine hb.congr' ?_
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with y hy
    simp only [slope_def_module, Matrix.mul_smul, inFrame_smul, Matrix.smul_apply]
    rw [frame_remainder hy hs]
  simpa only [out_in_frame] using tendsto_outFrame ht U

end StrongAdditivity
