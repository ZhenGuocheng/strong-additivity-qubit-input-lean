import StrongAdditivity.PinchingSequence
import StrongAdditivity.FinitePinching

/-! # Selecting a rapidly shrinking partition in varying dimensions -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {I : Type} [Fintype I] {s : DecayScale} {X : SeqMat A} {Y : I → SeqMat A}
open Filter Topology
open scoped Matrix.Norms.L2Operator

theorem adaptive_width {f : ℕ → ℝ} (hf : s.Fast f) (hp : ∀ j, 0 ≤ f j) :
    ∃ t : ℕ → ℝ, s.Fast t ∧ (∀ j, 0 < t j) ∧ ∀ j, f j ≤ t j ^ 4 := by
  have he := hf.add (s.fast_shift id tendsto_id)
  refine ⟨_,he.sqrt.sqrt,fun j => ?_,fun j => ?_⟩
  · exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (hp j) (pow_pos (s.pos j) _)))
  · have hh := pow_pos (s.pos j) (id j)
    rw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (add_nonneg (hp j) hh.le)]
    exact le_add_of_nonneg_right hh.le

theorem fast_pinching (hx : seqAdj X = X) (hb : ∀ i, s.HSBound (Y i))
    (hc : ∀ i, s.Near (X * Y i) (Y i * X)) :
    ∃ P : SeqPinch A, (s.Fast fun j => ‖X j - P.rounded j‖) ∧
      (∀ Z : SeqMat A, X * Z = Z * X → P.pin Z = Z) ∧ ∀ i, s.Near (Y i) (P.pin (Y i)) := by
  have hf (i : I) : s.Fast (fun j => hsSq (commMat (X j) (Y i j))) := by
    simp only [← HS_sq,sq]
    exact DecayScale.Fast.mul (hc i) (hc i)
  have hm (i : I) : s.Moderate (fun j => hsSq (Y i j)) := by
    simp only [← HS_sq]
    exact DecayScale.Moderate.pow (hb i) 2
  obtain ⟨t,ht,hp,hl⟩ := adaptive_width (DecayScale.Fast.sum hf)
    (fun j => Finset.sum_nonneg fun _ _ => hsSq_nonneg _)
  choose P he hg hs using fun j => pinching_exists (X := X j) (congrFun hx j)
    (fun i => Y i j) (hp j) (hl j)
  refine ⟨P,(ht.sqrt.add ht).of_bound ?_,fun Z hz => funext fun j =>
    hg j (Z j) (congrFun hz j),fun i => ?_⟩
  · exact Eventually.of_forall fun j => (abs_of_nonneg (norm_nonneg _)).trans_le (he j)
  · apply DecayScale.Fast.of_sq
    apply ((ht.mul ht).add (ht.sqrt.mul_mod (DecayScale.Moderate.sum hm))).of_bound
    refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (sq_nonneg _),HS_sq,← sq]
    exact hs j i

end StrongAdditivity
