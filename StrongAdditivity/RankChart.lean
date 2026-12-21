import StrongAdditivity.RankPivot

/-! # The transverse chart of a rank-two pivot -/

noncomputable section
namespace StrongAdditivity.RankSpace
open Matrix

variable {T I J : Type} [AddCommGroup T] [Module ℂ T] [Fintype I] [Fintype J]

theorem Pivot.has_chart {M : T →ₗ[ℂ] Matrix I J ℂ} (P : Pivot M) (hM : ∀ z, (M z).rank ≤ 2) :
    ∃ (R : Chart T I J) (l m : I → ℂ) (p q : J → ℂ), (M : T → Matrix I J ℂ) = R.array l m p q := by
  classical
  let l := fun i => entry M (Pi.single i 1) P.r P.w
  let m := fun i => entry M (Pi.single i 1) P.s P.w
  let p := fun j => entry M P.l (Pi.single j 1) P.w
  let q := fun j => entry M P.m (Pi.single j 1) P.w
  let n := fun i => Pi.single i 1 - l i • P.l - m i • P.m
  let t := fun j => Pi.single j 1 - p j • P.r - q j • P.s
  have hnr (i : I) : entry M (n i) P.r P.w = 0 := by
    simp only [n, entry_sub_left, entry_smul_left, P.lr, P.mr, l]
    ring
  have hns (i : I) : entry M (n i) P.s P.w = 0 := by
    simp only [n, entry_sub_left, entry_smul_left, P.ls, P.ms, m]
    ring
  have hlt (j : J) : entry M P.l (t j) P.w = 0 := by
    simp only [t, entry_sub_right, entry_smul_right, P.lr, P.ls, p]
    ring
  have hmt (j : J) : entry M P.m (t j) P.w = 0 := by
    simp only [t, entry_sub_right, entry_smul_right, P.mr, P.ms, q]
    ring
  have hh (i : I) (j : J) := P.transverse hM (n i) (t j) (hnr i) (hns i) (hlt j) (hmt j)
  let R : Chart T I J :=
    { a := entry M P.l P.r, b := entry M P.l P.s
      c := entry M P.m P.r, d := entry M P.m P.s
      x := fun i => entry M (n i) P.r, y := fun i => entry M (n i) P.s
      u := fun j => entry M P.l (t j), v := fun j => entry M P.m (t j)
      orth := fun i j z => (hh i j z).2.1
      cubic := fun i j z => (hh i j z).2.2 }
  refine ⟨R, l, m, p, q, ?_⟩
  funext z
  ext i j
  have he := (hh i j z).1
  simp only [Chart.array, Matrix.of_apply, R, n, t, entry_sub_left, entry_sub_right,
    entry_smul_left, entry_smul_right, entry_unit] at he ⊢
  linear_combination he

end StrongAdditivity.RankSpace
