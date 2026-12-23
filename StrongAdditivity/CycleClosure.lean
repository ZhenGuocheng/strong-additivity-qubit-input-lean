import StrongAdditivity.RemoveRegulation
import StrongAdditivity.Orbits

/-! # Lemma S1 from the continuous comparison on a single cycle -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

/-- Lemma S1(i), for arbitrary rectangular blocks and all Hermitian costs. -/
theorem two_block : TwoBlockEstimate := by
  intro B E D F _ _ _ _ _ _ _ _ V y C hc
  refine IntegralProbe.rectangular (cycleReg twoMatch twoMatch) V hc pair_cycle ?_ y
  intro a ha ha' t ht _
  exact pair_data V hc ha (by linarith) ht

/-- Lemma S1(ii), for arbitrary rectangular blocks and all diagonal costs. -/
theorem six_block : SixBlockEstimate := by
  intro D F _ _ _ _ y d
  refine IntegralProbe.rectangular (cycleReg sixRow sixCol) sixIso (diagC_herm d) hex_cycle ?_ y
  intro a ha ha' t ht _
  exact six_data d ha (by linarith) ht

theorem two_block_matrix : MatrixTwoBlock := twoBlock_iff_matrix.mp two_block

/-- Each slot is the matrix unit at the corresponding ordered pair. -/
theorem six_matrix_unit (s : Slot) :
    columns sixIso s = Matrix.single (position s).1 (position s).2 1 := by
  ext i j
  change sixIso.matrix (i,j) s = _
  rw [six_entry,Matrix.single_apply]
  cases he : position s with
  | mk a b => simp [eq_comm]

/-- Lemma S1(ii) as a matrix inequality. A single maximizer works for every
rectangular block size at the prescribed diagonal cost. -/
def MatrixSixBlock : Prop :=
  ∀ d : Slot → ℝ, ∃ x : PureVector Slot,
    (∀ z : PureVector Slot, Jscalar (columns sixIso) (diagC d) z.amp ≤
      Jscalar (columns sixIso) (diagC d) x.amp) ∧
    ∀ {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
      (Y : Slot → Matrix D F ℂ), tupleMass Y = 1 →
        J₀ (columns sixIso) (diagC d) Y ≤ Jscalar (columns sixIso) (diagC d) x.amp

theorem sixBlock_iff_matrix : SixBlockEstimate ↔ MatrixSixBlock := by
  constructor
  · intro h d
    obtain ⟨x,hx⟩ := scalar_maximum sixIso (diagC d)
    refine ⟨x,hx,?_⟩
    intro D F _ _ _ _ Y hy
    obtain ⟨z,hz⟩ := h (pack Y hy) d
    rw [← J₀_eq,← Jscalar_eq,blocks_pack] at hz
    exact hz.trans (hx z)
  · intro h D F _ _ _ _ y d
    obtain ⟨x,_,hx⟩ := h d
    exact ⟨x,by simpa only [J₀_eq,Jscalar_eq] using hx (blocks y) (blocks_unit y)⟩

end StrongAdditivity
