import StrongAdditivity.ScoreSupremum
import StrongAdditivity.PeakCompact
import StrongAdditivity.PolarFloor

/-! # Approaching the optimum by constrained maxima at large finite cutoffs -/

noncomputable section
namespace StrongAdditivity.Regulation
open QIT Matrix

variable {I B E A : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
    (u : Regulation I) {K : I → Matrix B E ℂ} {C : CMatrix I} {a b η : ℝ} {N : ℕ}

theorem near_mass (hk : OrthogonalMap K (fun _ => 1)) (hc : C.IsHermitian)
    {Y : I → CMatrix A} (h : -η < u.adjusted K C (u.optimum K C) N Y) :
    (tupleMass Y-1)^2 < η ∧
    u.optimum K C * tupleMass Y - η < u.score K C N Y := by
  rw [adjusted] at h
  have hl := u.score_le hk hc N Y
  constructor <;> linarith [sq_nonneg (tupleMass Y-1)]

theorem near_peak [Nonempty I] (hk : OrthogonalMap K (fun _ => 1)) (hc : C.IsHermitian)
    (hb : 0 < b) (k : ℕ) (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (Y : I → CMatrix A) (N : ℕ) (δ : ℝ),
      k ≤ N ∧ u.Cutoff b δ N ∧ u.Peak K C (u.optimum K C) N δ Y ∧
      -η < u.adjusted K C (u.optimum K C) N Y := by
  let c := u.optimum K C
  obtain ⟨A,_,_,X,n,hx,h⟩ := u.near_value K C hη
  obtain ⟨δ,hδ,Z,hz,hZ⟩ := gramFloor_near (by rw [hx]; norm_num : tupleMass X < 2)
    (u.continuous_adjusted K C c n) h continuous_mass_blocks
  obtain ⟨N,hN,hN'⟩ := u.cutoff_above hb hδ (max k n)
  obtain ⟨Y,hY,h₁,h₂⟩ := u.attain K C c (N := N) hz
  have hn := le_trans (le_max_right _ _) hN
  have hg : -η < u.adjusted K C c N Y :=
    hZ.trans_le ((sub_le_sub (sub_le_sub (u.score_mono K C hn Z) le_rfl) le_rfl).trans h₁)
  obtain ⟨hm,_⟩ := u.near_mass hk hc hg
  have hi : tupleMass Y < 2 := by nlinarith
  have hfloor : GramFloor δ Y := hY.2
  exact ⟨A,inferInstance,inferInstance,Y,N,δ,(le_max_left _ _).trans hN,hN',
    ⟨hδ,hfloor,hi,h₂⟩,hg⟩

theorem near_peak_tails [Nonempty I] (hk : RegularCoefficients K a) (hc : C.IsHermitian) :
    ∃ b : ℝ, 0 < b ∧
      (∀ r : ℝ, 0 < r → ∃ L : ℝ, 0 < L ∧
        ∀ (D : Type) [Fintype D] [DecidableEq D] (Y : I → CMatrix D) (N : ℕ) (δ : ℝ),
          u.Cutoff b δ N → u.Peak K C (u.optimum K C) N δ Y → u.Tails r L Y) ∧
      ∀ k : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 →
        ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (Y : I → CMatrix D) (N : ℕ) (δ : ℝ),
          k ≤ N ∧ u.Cutoff b δ N ∧ u.Peak K C (u.optimum K C) N δ Y ∧
          (tupleMass Y-1)^2 < η ∧ u.optimum K C * tupleMass Y - η < u.score K C N Y := by
  obtain ⟨b,hb,h⟩ := u.phaseBudget_exists K C a (u.optimum K C)
  refine ⟨b,hb,?_,?_⟩
  · intro r hr
    obtain ⟨L,hL,h'⟩ := u.peak_tail hk hc h hb hr
    exact ⟨L,hL,fun D _ _ => h' D D⟩
  intro k η hη hη'
  obtain ⟨D,_,_,Y,N,δ,hk',hN,hy,h'⟩ := u.near_peak hk.orthogonal hc hb k hη hη'
  exact ⟨D,inferInstance,inferInstance,Y,N,δ,hk',hN,hy,u.near_mass hk.orthogonal hc h'⟩

end StrongAdditivity.Regulation
