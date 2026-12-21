import StrongAdditivity.WeightedErrors

/-! # Polynomial norm bounds and weighted errors in varying matrix spaces -/

noncomputable section
namespace StrongAdditivity.DecayScale
open QIT Matrix Filter Topology

variable {s : DecayScale} {r : ℕ → ℝ} {A B : ℕ → Type}
  [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]
  {X Y X' Y' : (j : ℕ) → Matrix (A j) (B j) ℂ}

theorem Moderate.hs_of_mass (h : s.Moderate (fun j => hsSq (X j))) :
    s.Moderate (fun j => HS (X j)) :=
  Moderate.of_square (by simpa only [HS_sq] using h)

theorem Moderate.hs_sub (h : s.Moderate (fun j => HS (X j)))
    (hy : s.Moderate (fun j => HS (Y j))) :
    s.Moderate (fun j => HS (X j - Y j)) :=
  (h.add hy).of_bound (Eventually.of_forall fun _ =>
    (abs_of_nonneg (HS_nonneg _)).trans_le (HS_sub _ _))

theorem Negligible.hs_sub (h : s.Negligible r (fun j => HS (X j)))
    (hy : s.Negligible r (fun j => HS (Y j))) :
    s.Negligible r (fun j => HS (X j - Y j)) :=
  (h.add hy).of_bound (Eventually.of_forall fun _ =>
    (abs_of_nonneg (HS_nonneg _)).trans_le (HS_sub _ _))

theorem Negligible.hs_of_mass (h : s.Negligible (fun j => r j ^ 2) (fun j => hsSq (X j))) :
    s.Negligible r (fun j => HS (X j)) :=
  Negligible.of_square (by simpa only [HS_sq] using h)

theorem Negligible.replace_ip (hx : s.Negligible r (fun j => HS (X j - X' j)))
    (hy : s.Negligible r (fun j => HS (Y j - Y' j)))
    (hm : s.Moderate (fun j => HS (X' j))) (hn : s.Moderate (fun j => HS (Y j))) :
    s.Negligible r (fun j => ip (X j) (Y j) - ip (X' j) (Y' j)) := by
  apply ((hx.mul hn).add (hm.mul_negligible hy)).of_bound
  refine Eventually.of_forall fun j => ?_
  have he : ip (X j) (Y j) - ip (X' j) (Y' j) =
      ip (X j - X' j) (Y j) + ip (X' j) (Y j - Y' j) := by
    rw [ip_comm (X j-X' j),ip_sub,ip_comm (Y j),ip_comm (Y j),ip_sub]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (ip_bound _ _) (ip_bound _ _))

theorem Negligible.moderate_of_sub (h : s.Negligible r (fun j => HS (X j - Y j)))
    (hr : s.Moderate r) (hp : ∀ j, 0 < r j) (hy : s.Moderate (fun j => HS (Y j))) :
    s.Moderate (fun j => HS (X j)) := by
  apply ((h.fast hr hp).moderate.add hy).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (HS_nonneg _)]
  exact le_trans (by rw [sub_add_cancel] : HS (X j) ≤ HS (X j-Y j+Y j)) (HS_add _ _)

theorem Negligible.replace_mass (h : s.Negligible r (fun j => HS (X j - Y j)))
    (hr : s.Moderate r) (hp : ∀ j, 0 < r j) (hy : s.Moderate (fun j => HS (Y j))) :
    s.Negligible r (fun j => hsSq (X j) - hsSq (Y j)) := by
  simpa only [ip_self,HS_sq] using h.replace_ip h hy (h.moderate_of_sub hr hp hy)

end StrongAdditivity.DecayScale
