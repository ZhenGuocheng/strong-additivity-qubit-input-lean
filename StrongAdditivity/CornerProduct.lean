import StrongAdditivity.BlockRegister
import StrongAdditivity.CornerFrame
import StrongAdditivity.LocalLift

/-! # Entanglement of a labeled vector with product components -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B E : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

def attach (u : A → PureVector B) : ReferenceIsometry A (A × B) where
  matrix := Matrix.of fun p i => if p.1 = i then (u i).amp p.2 else 0
  isometry := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst j
        simpa [dotProduct] using ket_norm (u i)
      · simp [h]
    · intro a _ ha
      simp [ha]
    · simp

theorem attach_amp (u : Tri → PureVector B) (v : Tri → PureVector E)
    (y : PureVector (Tri × Tri)) (a c : Tri) (b : B) (e : E) :
    (liftKet ((attach u).prod (attach v)) y).amp ((a,b),(c,e)) =
      (u a).amp b * (v c).amp e * y.amp (a,c) := by
  simp [liftKet, ReferenceIsometry.prod, attach, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, ite_mul, mul_ite]

/-- Each active row or column carries its own fixed unit vector. -/
def CornerProduct (x : Tri × (B × E) → ℂ) :=
  ∃ (u : Tri → PureVector B) (v : Tri → PureVector E) (c : Tri → ℂ),
    ∀ i b e, x (i,b,e) = c i * ((u (cornerPos i).1).amp b * (v (cornerPos i).2).amp e)

theorem corner_factor (x : PureVector (Tri × (B × E))) (hx : CornerProduct x.amp) :
    ∃ (u : Tri → PureVector B) (v : Tri → PureVector E) (y : PureVector Tri),
      diagProb y.state = outcome x ∧
      liftKet (register corner.frame B E) x =
        liftKet ((attach u).prod (attach v)) (liftKet corner.frame y) := by
  obtain ⟨u,v,c,hc⟩ := hx
  have hm (i : Tri) : Complex.normSq (c i) = outcome x i := by
    have he : slice x i = c i • ((u (cornerPos i).1).prod (v (cornerPos i).2)).amp := by
      funext p
      exact hc i p.1 p.2
    change _ = mass (slice x i)
    rw [he, mass_smul, mass_ket, mul_one]
  have hn : (rankOneMatrix c).trace = 1 := by
    rw [trace_ket_real, mass_normSq]
    simp_rw [hm, Law.sum, Complex.ofReal_one]
  let y : PureVector Tri := ⟨c,hn⟩
  refine ⟨u,v,y,?_,?_⟩
  · apply Subtype.ext
    funext i
    exact (diag_ket y i).trans (hm i)
  · apply ket_ext
    funext p
    rcases p with ⟨⟨a,b⟩,d,e⟩
    rw [attach_amp]
    change ((register corner.frame B E).matrix *ᵥ x.amp) _ =
      _ * (corner.frame.matrix *ᵥ c) (a,d)
    rw [register_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [corner_entry, hc]
    split_ifs with h
    · have ha : a = (cornerPos i).1 := congrArg Prod.fst h
      have hd : d = (cornerPos i).2 := congrArg Prod.snd h
      rw [ha, hd]
      ring
    · simp

theorem ent_corner (x : PureVector (Tri × (B × E))) (hx : CornerProduct x.amp) :
    ent (liftKet (register corner.frame B E) x) =
      signal corner.frame.outputChannel (rootKet (outcome x)) := by
  obtain ⟨u,v,y,hy,he⟩ := corner_factor x hx
  rw [he, ent_local, corner_ent, hy]

end StrongAdditivity
