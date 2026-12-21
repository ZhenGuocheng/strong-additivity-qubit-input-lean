import StrongAdditivity.FlagLimit
import StrongAdditivity.ScoreContinuous

/-! # Removing private flags by compactness of scalar witnesses -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Filter Topology Set
open scoped Kronecker

theorem closed_witness {X : Type} [TopologicalSpace X] [CompactSpace X]
    {f : ℝ → ℝ} {g : ℝ × X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a, 0 < a → a ≤ 1 → ∃ x, f a ≤ g (a,x)) :
    ∃ x, f 0 ≤ g (0,x) := by
  let S := {p : ℝ × X | f p.1 ≤ g p}
  have hs : IsClosed (Prod.fst '' S) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_le (hf.comp continuous_fst) hg)
  have ht : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h₁ : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have h₀ : (0 : ℝ) ∈ Prod.fst '' S := by
    apply hs.mem_of_tendsto ht
    filter_upwards [h₁,ht.eventually (gt_mem_nhds zero_lt_one)] with a ha ha'
    obtain ⟨x,hx⟩ := h a ha (le_of_lt ha')
    exact ⟨(a,x),hx,rfl⟩
  obtain ⟨⟨a,x⟩,hx,ha⟩ := h₀
  change a = 0 at ha
  subst a
  exact ⟨x,hx⟩

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [Fintype D] [DecidableEq D] [Fintype F]

omit [Fintype I] [Fintype B] [Fintype E] [DecidableEq B] in
theorem continuous_flag (K : I → Matrix B E ℂ) (i : I) :
    Continuous (fun a => flagged a K i) := by
  have h : Continuous (fun a : ℝ => flagVector a i) := by
    apply continuous_pi
    rintro (_|j)
    · simp only [flagVector]
      fun_prop
    · by_cases he : i = j <;> simp [flagVector,he] <;> fun_prop
  have hp : Continuous (fun a => rankOneMatrix (flagVector a i)) := by
    apply continuous_matrix
    intro j k
    simp only [rankOneMatrix_apply]
    exact ((continuous_apply j).comp h).mul ((continuous_apply k).comp h).star
  apply continuous_matrix
  intro j k
  simp only [flagged,flagProj, Matrix.kroneckerMap_apply]
  exact (hp.matrix_elem _ _).mul continuous_const

theorem continuous_J₀_flag (K : I → Matrix B E ℂ) (C : CMatrix I) (Y : I → Matrix D F ℂ) :
    Continuous (fun a => J₀ (flagged a K) C Y) := by
  have he : Continuous (fun a => combine (flagged a K) Y) := by
    refine continuous_finsetSum _ fun i _ => ?_
    apply continuous_matrix
    intro j k
    simp only [Matrix.kronecker,Matrix.kroneckerMap_apply]
    exact ((continuous_flag K i).matrix_elem _ _).mul continuous_const
  exact ((continuous_G.comp he).sub continuous_const).sub continuous_const

theorem continuous_Jscalar_flag (K : I → Matrix B E ℂ) (C : CMatrix I) :
    Continuous (fun p : ℝ × PureVector I => Jscalar (flagged p.1 K) C p.2.amp) := by
  have h (i : I) : Continuous (fun p : ℝ × PureVector I => p.2.amp i) :=
    (continuous_apply i).comp (PureVector.continuous_amp.comp continuous_snd)
  have hg : Continuous (fun p : ℝ × PureVector I => scalarCombine (flagged p.1 K) p.2.amp) :=
    continuous_finsetSum _ fun i _ => (h i).smul ((continuous_flag K i).comp continuous_fst)
  apply Continuous.sub
  · apply Continuous.sub (continuous_G.comp hg)
    exact continuous_finsetSum _ fun i _ =>
      Real.continuous_mul_log.comp (Complex.continuous_normSq.comp (h i))
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => continuous_const.mul ((h i).star.mul (h j)))

theorem remove_flags (K : I → Matrix B E ℂ) (C : CMatrix I) (Y : I → Matrix D F ℂ)
    (h : ∀ a, 0 < a → a ≤ 1 → ∃ x : PureVector I,
      J₀ (flagged a K) C Y ≤ Jscalar (flagged a K) C x.amp) :
    ∃ x : PureVector I, J₀ K C Y ≤ Jscalar K C x.amp := by
  obtain ⟨x,hx⟩ := closed_witness (continuous_J₀_flag K C Y) (continuous_Jscalar_flag K C) h
  refine ⟨x,?_⟩
  classical
  change J₀ (flagged 0 K) C Y ≤ Jscalar (flagged 0 K) C x.amp at hx
  rwa [J₀_flag_zero,Jscalar_flag_zero] at hx

end StrongAdditivity
