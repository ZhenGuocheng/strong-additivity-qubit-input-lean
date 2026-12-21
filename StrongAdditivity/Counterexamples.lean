import StrongAdditivity.Compression
import StrongAdditivity.Choi

/-! # Equivalent witness tests and dimensional consequences of Corollary 2 -/

noncomputable section
namespace StrongAdditivity
open QIT

variable {A B C D E F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

/-- Equivalence at fixed output dimensions. Both inputs of the compressed
test have the same dimension. A pure witness may be on arbitrary inputs. -/
theorem qubit_iff_schmidt_two (B D : Type) [Fintype B] [DecidableEq B] [Fintype D]
    [DecidableEq D] :
    (∀ r : ℕ, 0 < r → r ≤ 2 → ∀ (Φ : Channel (Fin r) B) (Ψ : Channel (Fin r) D),
        Smin (Φ.prod Ψ) = Smin Φ + Smin Ψ) ↔
    (∀ {A C : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
        (Φ : Channel A B) (Ψ : Channel C D) (z : PureVector (A × C)),
        schmidtRank z.amp ≤ 2 → ¬ Violation Φ Ψ z.state) := by
  constructor
  · intro h A C _ _ _ _ Φ Ψ z hz
    exact no_low_schmidt_of_small_inputs h Φ Ψ z hz
  · intro h r hp hr Φ Ψ
    let : Nonempty (Fin r) := ⟨⟨0, hp⟩⟩
    by_contra hne
    obtain ⟨z, hz⟩ := (failure_iff Φ Ψ).mp hne
    apply h Φ Ψ z _ hz
    rw [← rank_left]
    exact z.state.marginalA.matrix.rank_le_card_width.trans ((Fintype.card_fin _).trans_le hr)

def LargeDilation (V : ReferenceIsometry A (B × E)) : Prop :=
  3 ≤ Fintype.card A ∧ 3 ≤ Fintype.card B ∧ 3 ≤ Fintype.card E ∧
    3 ≤ V.outputChannel.map.choi.rank

theorem violation_dimensions (hA : TwoBlockEstimate) (hB : UpperTwoPure)
    (V : ReferenceIsometry A (B × E)) (W : ReferenceIsometry C (D × F)) (τ : State (A × C))
    (h : Violation V.outputChannel W.outputChannel τ) : LargeDilation V ∧ LargeDilation W := by
  obtain ⟨⟨hr, hu⟩, hs, hv⟩ := violation_supports hA hB V W τ h
  exact ⟨dimensions_of_high_rank V _ hr hu, dimensions_of_high_rank W _ hs hv⟩

theorem failure_dimensions (hA : TwoBlockEstimate) (hB : UpperTwoPure)
    [Nonempty A] [Nonempty C] (V : ReferenceIsometry A (B × E)) (W : ReferenceIsometry C (D × F))
    (h : Smin (V.outputChannel.prod W.outputChannel) ≠ Smin V.outputChannel + Smin W.outputChannel) :
    LargeDilation V ∧ LargeDilation W := by
  obtain ⟨z, hz⟩ := (failure_iff _ _).mp h
  exact violation_dimensions hA hB V W z.state hz

theorem failure_choi (hB : UpperTwoPure) [Nonempty A] [Nonempty C]
    (Φ : Channel A B) (Ψ : Channel C D) (h : Smin (Φ.prod Ψ) ≠ Smin Φ + Smin Ψ) :
    3 ≤ Φ.map.choi.rank ∧ 3 ≤ Ψ.map.choi.rank := by
  have aux {I J K L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L] [Nonempty I] [Nonempty K]
      (N : Channel I J) (M : Channel K L) (τ : State (I × K)) (hv : Violation N M τ) :
      3 ≤ N.map.choi.rank := by
    by_contra! hr
    have hmin := low_output_minimum hB N M
      (fun x => (output_rank_le_choi N x).trans (Nat.le_of_lt_succ hr))
    rw [Violation, ← hmin] at hv
    exact hv.not_ge (Smin_le _ _)
  obtain ⟨z, hz⟩ := (failure_iff Φ Ψ).mp h
  have hv : Violation Φ Ψ z.state := hz
  exact ⟨aux Φ Ψ _ hv, aux Ψ Φ _ hv.flip⟩

/-- In a qubit register of size `q` there is room for at most `2^q` levels. -/
theorem two_qubits_of_three {d q : ℕ} (h : 3 ≤ d) (hc : d ≤ 2 ^ q) : 2 ≤ q := by
  by_contra! hh
  interval_cases q <;> norm_num at hc <;> omega

theorem LargeDilation.qubits {V : ReferenceIsometry A (B × E)} (h : LargeDilation V)
    {q r : ℕ} (hA : Fintype.card A ≤ 2 ^ q) (hB : Fintype.card B ≤ 2 ^ r) :
    2 ≤ q ∧ 2 ≤ r := ⟨two_qubits_of_three h.1 hA, two_qubits_of_three h.2.1 hB⟩

end StrongAdditivity
