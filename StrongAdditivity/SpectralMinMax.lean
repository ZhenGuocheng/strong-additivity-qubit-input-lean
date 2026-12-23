import StrongAdditivity.CutDimension

/-! # Order of eigenvalues by intersecting two spectral subspaces -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]
  {X Y P Q T V W : CMatrix A} {a b s r δ μ : ℝ}

theorem separated_subspaces (U R : BasisU A) (s t : Finset A)
    (h : X ≤ Y) (ha : a • cut U s ≤ cut U s * X * cut U s)
    (hb : cut R t * Y * cut R t ≤ b • cut R t) (hab : b < a) :
    s.card + t.card ≤ Fintype.card A := by
  have hd : Disjoint (cut U s).mulVecLin.range (cut R t).mulVecLin.range := by
    rw [Submodule.disjoint_def]
    intro v hu hr
    have hp := (rankOneMatrix_pos v).nonneg
    have hlo := trPair_mono hp ha
    have hhi := trPair_mono hp hb
    rw [trPair_smul,mass_pair_cut U s hu,compress_pair U s hu] at hlo
    rw [trPair_smul,mass_pair_cut R t hr,compress_pair R t hr] at hhi
    have hh := hlo.trans ((trPair_mono hp h).trans hhi)
    by_contra hv
    have hm := (mass_nonneg v).lt_of_ne (Ne.symm (mt (mass_zero_iff v).mp hv))
    exact (not_lt.mpr hh) (mul_lt_mul_of_pos_right hab hm)
  have hh := Submodule.finrank_add_finrank_le_of_disjoint hd
  rw [Module.finrank_pi] at hh
  rw [← cut_rank U s,← cut_rank R t]
  exact hh

theorem lower_cut (U : BasisU A) {d : A → ℝ} (h : inFrame U X = realDiag d)
    (s : Finset A) (ha : ∀ i ∈ s, a ≤ d i) :
    a • cut U s ≤ cut U s * X * cut U s := by
  rw [← inFrame_mono_iff U,inFrame_smul,frame_cut,realDiag_smul,cut_compress U s h]
  apply realDiag_mono
  intro i
  by_cases hi : i ∈ s
  · simpa only [hi,ite_true,mul_one] using ha i hi
  simp [hi]

theorem upper_cut (U : BasisU A) {d : A → ℝ} (h : inFrame U Y = realDiag d)
    (t : Finset A) (hb : ∀ i ∈ t, d i ≤ b) :
    cut U t * Y * cut U t ≤ b • cut U t := by
  rw [← inFrame_mono_iff U,inFrame_smul,frame_cut,realDiag_smul,cut_compress U t h]
  apply realDiag_mono
  intro i
  by_cases hi : i ∈ t
  · simpa only [hi,ite_true,mul_one] using hb i hi
  simp [hi]

/-- The finite-dimensional min–max comparison. The two cuts contain
index i and together cover all indices in the common decreasing order. -/
theorem eigen_mono (hx : X.IsHermitian) (hy : Y.IsHermitian) (h : X ≤ Y) (i : A) :
    hx.eigenvalues i ≤ hy.eigenvalues i := by
  by_contra! hi
  let s := Finset.univ.filter (fun j => hx.eigenvalues i ≤ hx.eigenvalues j)
  let t := Finset.univ.filter (fun j => hy.eigenvalues j ≤ hy.eigenvalues i)
  have hs := lower_cut _ (hermitian_frame hx) s
    (a := hx.eigenvalues i) (fun _ hj => (Finset.mem_filter.mp hj).2)
  have ht := upper_cut _ (hermitian_frame hy) t
    (b := hy.eigenvalues i) (fun _ hj => (Finset.mem_filter.mp hj).2)
  have hl := separated_subspaces _ _ _ _ h hs ht hi
  have hst : s ∪ t = Finset.univ := by
    ext j
    simp only [s,t,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    let e : A ≃ Fin (Fintype.card A) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    rcases le_total (e j) (e i) with hj|hj
    · exact Or.inl (hx.eigenvalues₀_antitone hj)
    · exact Or.inr (hy.eigenvalues₀_antitone hj)
  have h0 : 0 < (s ∩ t).card := Finset.card_pos.mpr ⟨i,by simp [s,t]⟩
  have hh := Finset.card_union_add_card_inter s t
  rw [hst,Finset.card_univ] at hh
  omega

end StrongAdditivity.IntegralProbe
