import StrongAdditivity.ChiAdditivity
import StrongAdditivity.EntanglementCost
import QIT.Coding.Classical.HSWLimit

/-!
# Operational classical capacity in nats

The asymptotic equality uses the direct and converse parts of Lean-QIT's
Holevo–Schumacher–Westmoreland theorem. All copy numbers refer to actual
tensor powers of the channels.
-/

noncomputable section
namespace StrongAdditivity
open QIT Filter
open scoped Topology

variable {A B C D E F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

def capacity (Φ : Channel A B) := Channel.classicalCapacity.{0,0,0} Φ * Real.log 2

def blockChi (Φ : Channel A B) (n : ℕ) := chi (Φ.tensorPower n)

theorem capacity_limit [Nonempty A] [Nonempty B] (Φ : Channel A B) :
    Tendsto (fun n : ℕ => blockChi Φ n / n) atTop (𝓝 (capacity Φ)) := by
  have h : Tendsto (fun n : ℕ => Channel.blockHolevoInformation.{0,0,0} Φ n / (n : ℝ)) atTop
      (𝓝 (Channel.regularizedHolevoInformation.{0,0,0} Φ)) := by
    rw [Metric.tendsto_atTop]
    simp only [Real.dist_eq]
    exact Channel.regularizedHolevoInformation_limit.{0,0,0} Φ
  rw [capacity, Channel.classicalCapacity_eq_regularizedHolevoInformation.{0,0,0,0}]
  refine (h.mul_const (Real.log 2)).congr' (Eventually.of_forall fun n => ?_)
  unfold blockChi chi Channel.blockHolevoInformation
  ring

variable [Nonempty A] [Nonempty C]

theorem chi_tail_succ (Φ : Channel A B) (n : ℕ) (Ψ : Channel C D) :
    chi ((Φ.tensorPower (n + 1)).prod Ψ) = chi (Φ.prod ((Φ.tensorPower n).prod Ψ)) := by
  let : Nonempty (QIT.TensorPower A n) := tensorPower_nonempty_of_nonempty n
  exact chi_assoc Φ (Φ.tensorPower n) Ψ

omit [Nonempty A] in
theorem chi_tail_zero (Φ : Channel A B) (Ψ : Channel C D) :
    chi ((Φ.tensorPower 0).prod Ψ) = chi Ψ := chi_unit_left Ψ

theorem StrongChannel.blockChi_add_tail {Φ : Channel A B} (h : StrongChannel Φ)
    (Ψ : Channel C D) (n : ℕ) :
    ∀ {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] [Nonempty E]
      (Θ : Channel E F), chi (((Φ.prod Ψ).tensorPower n).prod Θ) =
        n * chi Φ + chi ((Ψ.tensorPower n).prod Θ) := by
  induction n with
  | zero =>
    intro E F _ _ _ _ _ Θ
    rw [chi_tail_zero, chi_tail_zero, Nat.cast_zero, zero_mul, zero_add]
  | succ n ih =>
    intro E F _ _ _ _ _ Θ
    let : Nonempty (QIT.TensorPower (A × C) n) := tensorPower_nonempty_of_nonempty n
    let : Nonempty (QIT.TensorPower C n) := tensorPower_nonempty_of_nonempty n
    rw [chi_tail_succ, chi_tail_succ, chi_assoc Φ Ψ, h.chi_add,
      chi_exchange Ψ, ih, chi_exchange Ψ, Nat.cast_succ]
    ring

theorem StrongChannel.blockChi_add {Φ : Channel A B} (h : StrongChannel Φ)
    (Ψ : Channel C D) (n : ℕ) :
    blockChi (Φ.prod Ψ) n = n * chi Φ + blockChi Ψ n := by
  let : Nonempty (QIT.TensorPower (A × C) n) := tensorPower_nonempty_of_nonempty n
  let : Nonempty (QIT.TensorPower C n) := tensorPower_nonempty_of_nonempty n
  have he := h.blockChi_add_tail Ψ n Channel.unit.{0,0}
  rw [chi_unit_right, chi_unit_right] at he
  exact he

theorem StrongChannel.blockChi_single {Φ : Channel A B} (h : StrongChannel Φ) (n : ℕ) :
    blockChi Φ n = n * chi Φ := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact chi_unit
  | succ n ih =>
    let : Nonempty (QIT.TensorPower A n) := tensorPower_nonempty_of_nonempty n
    change chi (Φ.prod (Φ.tensorPower n)) = _
    rw [h.chi_add, ← blockChi, ih, Nat.cast_succ]
    ring

variable [Nonempty B] [Nonempty D]

theorem StrongChannel.capacity_add {Φ : Channel A B} (h : StrongChannel Φ) (Ψ : Channel C D) :
    capacity (Φ.prod Ψ) = chi Φ + capacity Ψ :=
  regularized_add (capacity_limit _) (capacity_limit _) (h.blockChi_add Ψ)

omit [Nonempty B] in
/-- The one-dimensional partner can be removed independently of the rest of
the channel block. -/
theorem chi_unit_partner_tail (Φ : Channel A B) (n : ℕ) :
    ∀ {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] [Nonempty E]
      (Θ : Channel E F), chi (((Φ.prod Channel.unit.{0,0}).tensorPower n).prod Θ) =
        chi ((Φ.tensorPower n).prod Θ) := by
  induction n with
  | zero =>
    intro E F _ _ _ _ _ Θ
    rw [chi_tail_zero, chi_tail_zero]
  | succ n ih =>
    intro E F _ _ _ _ _ Θ
    let : Nonempty (QIT.TensorPower (A × PUnit.{1}) n) := tensorPower_nonempty_of_nonempty n
    let : Nonempty (QIT.TensorPower A n) := tensorPower_nonempty_of_nonempty n
    rw [chi_tail_succ, chi_tail_succ, chi_assoc Φ Channel.unit.{0,0},
      chi_exchange Φ Channel.unit.{0,0}, chi_unit_left, chi_exchange Φ, ih, chi_exchange Φ]

omit [Nonempty B] in
theorem blockChi_unit_partner (Φ : Channel A B) (n : ℕ) :
    blockChi (Φ.prod Channel.unit.{0,0}) n = blockChi Φ n := by
  let : Nonempty (QIT.TensorPower (A × PUnit.{1}) n) := tensorPower_nonempty_of_nonempty n
  let : Nonempty (QIT.TensorPower A n) := tensorPower_nonempty_of_nonempty n
  have he := chi_unit_partner_tail Φ n Channel.unit.{0,0}
  rw [chi_unit_right, chi_unit_right] at he
  exact he

theorem capacity_unit_partner (Φ : Channel A B) :
    capacity (Φ.prod Channel.unit.{0,0}) = capacity Φ := by
  apply tendsto_nhds_unique (capacity_limit _)
  exact (capacity_limit Φ).congr' (Eventually.of_forall fun n =>
    congrArg (fun x : ℝ => x / (n : ℝ)) (blockChi_unit_partner Φ n).symm)

theorem blockChi_unit (n : ℕ) : blockChi Channel.unit.{0,0} n = 0 := by
  induction n with
  | zero => exact chi_unit
  | succ n ih =>
    let : Nonempty (QIT.TensorPower PUnit.{1} n) := tensorPower_nonempty_of_nonempty n
    change chi (Channel.unit.{0,0}.prod (Channel.unit.{0,0}.tensorPower n)) = _
    rw [chi_unit_left]
    exact ih

theorem capacity_unit : capacity Channel.unit.{0,0} = 0 :=
  regularized_single (u := blockChi Channel.unit.{0,0}) (capacity_limit _) fun n =>
    by rw [blockChi_unit, mul_zero]

/-- Take a one-dimensional partner in the capacity identity. -/
theorem StrongChannel.capacity_eq {Φ : Channel A B} (h : StrongChannel Φ) :
    capacity Φ = chi Φ := by
  rw [← capacity_unit_partner Φ, h.capacity_add, capacity_unit, add_zero]

/-- All three equalities in Corollary 5 from the channel roof inequality. -/
theorem StrongChannel.communication {Φ : Channel A B} (h : StrongChannel Φ) (Ψ : Channel C D) :
    chi (Φ.prod Ψ) = chi Φ + chi Ψ ∧ capacity Φ = chi Φ ∧
      capacity (Φ.prod Ψ) = chi Φ + capacity Ψ :=
  ⟨h.chi_add Ψ, h.capacity_eq, h.capacity_add Ψ⟩

theorem qubit_communication (hs : TwoBlockEstimate) (Φ : Channel A B) (Ψ : Channel C D)
    (ha : Fintype.card A ≤ 2) :
    chi (Φ.prod Ψ) = chi Φ + chi Ψ ∧ capacity Φ = chi Φ ∧
      capacity (Φ.prod Ψ) = chi Φ + capacity Ψ :=
  (strongChannel_qubit hs Φ ha).communication Ψ

theorem low_output_communication (hs : UpperTwoPure) (Φ : Channel A B) (Ψ : Channel C D)
    (hp : PureOutputRankLE Φ 2) :
    chi (Φ.prod Ψ) = chi Φ + chi Ψ ∧ capacity Φ = chi Φ ∧
      capacity (Φ.prod Ψ) = chi Φ + capacity Ψ :=
  (strongChannel_output_rank hs Φ hp).communication Ψ

end StrongAdditivity
