import StrongAdditivity.Regulation
import StrongAdditivity.PhaseDomain

/-! # Continuity of the finite-scale functionals -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {I B E D F T : Type} [Fintype I] [Fintype D] [Fintype F] [TopologicalSpace T]

theorem continuous_mass_blocks : Continuous (tupleMass (I := I) (D := D) (F := F)) := by
  unfold tupleMass hsInner
  refine continuous_finsetSum _ fun i _ => ?_
  exact Complex.continuous_re.comp (((continuous_apply i).matrix_conjTranspose.matrix_mul
    (continuous_apply i)).matrix_trace)

omit [Fintype D] [Fintype F] in
theorem continuous_combine (K : I → Matrix B E ℂ) :
    Continuous (combine (D := D) (F := F) K) := by
  unfold combine
  refine continuous_finsetSum _ fun i _ => ?_
  apply continuous_matrix
  intro j k
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply]
  exact continuous_const.mul ((continuous_apply i).matrix_elem _ _)

theorem continuous_cost (C : CMatrix I) :
    Continuous (blockCost (D := D) (F := F) C) := by
  unfold blockCost hsInner
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact continuous_const.mul (((continuous_apply i).matrix_conjTranspose.matrix_mul
    (continuous_apply j)).matrix_trace)

variable [DecidableEq D] [DecidableEq F]

omit [DecidableEq F] in
theorem continuous_G : Continuous (G (A := D) (B := F)) :=
  continuous_g_hermitian (continuous_id.matrix_mul continuous_id.matrix_conjTranspose)
    (fun _ => (posSemidef_self_mul_conjTranspose _).isHermitian)

theorem continuous_mixGain {X Y : T → CMatrix D} (hx : Continuous X) (hy : Continuous Y)
    (hp : ∀ t, 0 ≤ X t) (hq : ∀ t, 0 ≤ Y t) :
    Continuous (fun t => mixGain (X t) (Y t)) :=
  ((continuous_g_hermitian (hx.add hy)
    (fun t => (nonneg_iff_posSemidef.mp (add_nonneg (hp t) (hq t))).isHermitian)).sub
    (continuous_g_hermitian hx (fun t => (nonneg_iff_posSemidef.mp (hp t)).isHermitian))).sub
    (continuous_g_hermitian hy (fun t => (nonneg_iff_posSemidef.mp (hq t)).isHermitian))

theorem continuous_linkPenalty {X Y : T → CMatrix D} (hx : Continuous X) (hy : Continuous Y)
    (hp : ∀ t, 0 ≤ X t) (hq : ∀ t, 0 ≤ Y t) {p : ℝ} (h : 0 < p) (q : ℝ) (N : ℕ) :
    Continuous (fun t => linkPenalty p q N (X t) (Y t)) := by
  unfold linkPenalty
  refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
  exact (continuous_mixGain hx ((continuous_const (y := p^k)).smul hy) hp
    (fun t => smul_nonneg (pow_nonneg h.le k) (hq t))).add
      (continuous_mixGain hy ((continuous_const (y := p^k)).smul hx) hq
        (fun t => smul_nonneg (pow_nonneg h.le k) (hp t)))

variable [Fintype B] [DecidableEq B] [Fintype E]

omit [DecidableEq F] in
theorem continuous_J₀ (K : I → Matrix B E ℂ) (C : CMatrix I) :
    Continuous (J₀ (D := D) (F := F) K C) :=
  ((continuous_G.comp (continuous_combine K)).sub
    (continuous_finsetSum _ (fun i _ => continuous_G.comp (continuous_apply i)))).sub
    (Complex.continuous_re.comp (continuous_cost C))

namespace Regulation
variable (u : Regulation I)

omit [DecidableEq F] in
theorem continuous_side (m : Matching I) (N : ℕ) :
    Continuous (u.side (D := D) (F := F) m N) := by
  let X (i : I) (Y : I → Matrix D F ℂ) := Y i * (Y i)ᴴ
  have hc (i) : Continuous (X i) :=
    (continuous_apply i).matrix_mul (continuous_apply i).matrix_conjTranspose
  have hp (i Y) : 0 ≤ X i Y := (posSemidef_self_mul_conjTranspose _).nonneg
  exact (continuous_finsetSum Finset.univ fun i _ => continuous_linkPenalty
    (hc i) (hc (m.mate i)) (hp i) (hp (m.mate i)) u.p_pos u.q N).div_const 2

theorem continuous_penalty (N : ℕ) :
    Continuous (u.penalty (D := D) (F := F) N) := by
  have hh : Continuous (adjBlocks (I := I) (D := D) (F := F)) :=
    continuous_pi fun i => (continuous_apply i).matrix_conjTranspose
  exact (u.continuous_side u.row N).add ((u.continuous_side u.col N).comp hh)

theorem continuous_score (K : I → Matrix B E ℂ) (C : CMatrix I) (N : ℕ) :
    Continuous (u.score (D := D) (F := F) K C N) :=
  (continuous_J₀ K C).add (continuous_const.mul (u.continuous_penalty N))

theorem continuous_adjusted (K : I → Matrix B E ℂ) (C : CMatrix I) (c : ℝ) (N : ℕ) :
    Continuous (u.adjusted (D := D) (F := F) K C c N) :=
  ((u.continuous_score K C N).sub (continuous_const.mul continuous_mass_blocks)).sub
    ((continuous_mass_blocks.sub continuous_const).pow 2)

end Regulation
end StrongAdditivity
