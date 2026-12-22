import StrongAdditivity.PencilMaximum

/-! # Linear control of the eigenvalues near zero

Only the base point is Hermitian. Multiplicities in its zero eigenspace are unrestricted.
-/

noncomputable section
namespace StrongAdditivity.Reflection
open Polynomial Matrix Filter Topology
open scoped Matrix.Norms.Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem spec_real {A : Matrix ι ι ℂ} (ha : A.IsHermitian)
    {x : ℂ} (hx : x ∈ spectrum ℂ A) : x.im = 0 := by
  rw [mem_spec,ha.roots_charpoly_eq_eigenvalues] at hx
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
  rfl

theorem herm_poly_zero {A : Matrix ι ι ℂ} (ha : A.IsHermitian) (P : ℂ[X])
    (hp : ∀ i, P.eval (ha.eigenvalues i : ℂ) = 0) : aeval A P = 0 := by
  let v := fun i => (ha.eigenvalues i : ℂ)
  have hv : aeval v P = 0 := by
    funext i
    rw [aeval_pi_apply₂,coe_aeval_eq_eval]
    exact hp i
  let e : (ι → ℂ) →ₐ[ℂ] Matrix ι ι ℂ := Matrix.diagonalAlgHom ℂ
  let U := Unitary.conjStarAlgAut ℂ _ ha.eigenvectorUnitary
  have he : A = U (e v) := ha.spectral_theorem
  rw [he,aeval_algHom_apply,aeval_algHom_apply,hv,map_zero,map_zero]

theorem zero_factor {A : Matrix ι ι ℂ} (ha : A.IsHermitian) :
    ∃ Q : ℂ[X], Q.eval 0 ≠ 0 ∧ aeval A (X * Q) = 0 := by
  classical
  let v := fun i => (ha.eigenvalues i : ℂ)
  let Q := fun i => if v i = 0 then (1 : ℂ[X]) else X - C (v i)
  refine ⟨∏ i, Q i,?_,herm_poly_zero ha _ ?_⟩
  · rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    by_cases h : v i = 0 <;> simp [Q,h]
  · intro i
    change (X * ∏ i, Q i).eval (v i) = 0
    rw [eval_mul,eval_X,eval_prod]
    by_cases h : v i = 0
    · rw [h,zero_mul]
    exact mul_eq_zero.mpr (Or.inr (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Q,h])))

structure Cluster (A B : Matrix ι ι ℂ) where
  radius : ℝ
  bound : ℝ
  pos : 0 < radius
  bpos : 0 < bound
  gap : ∀ x ∈ spectrum ℂ A, x = 0 ∨ radius < ‖x‖
  near : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ x ∈ spectrum ℂ (pencil A B w),
      ‖x‖ < radius → ‖x‖ ≤ bound * ‖w‖

theorem cluster {A : Matrix ι ι ℂ} (ha : A.IsHermitian) (B : Matrix ι ι ℂ) :
    Nonempty (Cluster A B) := by
  obtain ⟨Q,hq,hp⟩ := zero_factor ha
  let c := ‖Q.eval 0‖ / 2
  have hc : 0 < c := half_pos (norm_pos_iff.mpr hq)
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp
    (Q.continuous.norm.continuousAt.eventually (lt_mem_nhds
      (show c < ‖Q.eval 0‖ from half_lt_self (norm_pos_iff.mpr hq))))
  let P := X * Q
  have hh := (diff_poly (diff_pencil A B 0) P).isBigO_sub
  obtain ⟨K,hK,ht⟩ := hh.exists_pos
  let L := K * ‖(1 : Matrix ι ι ℂ)‖ + 1
  have hl : 0 < L := by unfold L; positivity
  refine ⟨⟨r/2,L/c,half_pos hr,div_pos hl hc,?_,?_⟩⟩
  · intro x hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    right
    by_contra! hg
    have hv := spectrum.norm_le_norm_mul_of_mem (spec_eval hx P)
    change ‖(X * Q).eval x‖ ≤ ‖aeval A (X * Q)‖ * _ at hv
    rw [eval_mul,eval_X,norm_mul,hp,norm_zero,zero_mul] at hv
    exact (mul_pos (norm_pos_iff.mpr hx0) (hc.trans (@hs x (by
      rw [dist_zero_right]; linarith)))).not_ge hv
  · filter_upwards [ht.bound] with w hw
    intro x hx hg
    have hv := spectrum.norm_le_norm_mul_of_mem (spec_eval hx P)
    simp only [P,pencil,zero_smul,add_zero,hp,sub_zero] at hw
    have hxq := @hs x (by rw [dist_zero_right]; linarith)
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    apply (mul_le_mul_of_nonneg_left (le_of_lt hxq) (norm_nonneg x)).trans
    simp only [P,eval_mul,eval_X,norm_mul] at hv
    refine hv.trans ((mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ?_)
    unfold L
    nlinarith [norm_nonneg w]

end StrongAdditivity.Reflection
