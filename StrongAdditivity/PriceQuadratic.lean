import StrongAdditivity.BinaryGrid

/-! # Polarization of the visible and auxiliary charges -/

noncomputable section
namespace StrongAdditivity.Binary
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {A B : Type} [Fintype A] [Fintype B]

theorem line_sq (X Y : Matrix A B ℂ) (t : ℝ) :
    hsSq (X + t • Y) = hsSq X + t * (hsSq (X+Y) - hsSq X - hsSq Y) + t^2 * hsSq Y := by
  have h (X : Matrix A B ℂ) : hsSq X = ip X X := by rw [ip_self,HS_sq]
  rw [h,h,h,h,ip_add,ip_smul,ip_comm _ X,ip_comm (X + _) Y,ip_add,ip_smul,ip_add,ip_smul,
    ip_add (X+Y),ip_comm (X+Y) X,ip_comm (X+Y) Y,ip_add,ip_add]
  ring

theorem size_line (X Y : Grid A) (t : ℝ) :
    size (X + t • Y) = size X + t * (size (X+Y) - size X - size Y) + t^2 * size Y := by
  simp only [size,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,line_sq]
  ring

theorem price_sum {I : Type} [Fintype I] (u : I → ℝ) (X Y : I → Matrix A B ℂ) (t : ℝ) :
    (∑ i, u i * hsSq (X i + t • Y i)) = (∑ i, u i * hsSq (X i)) +
      t * ((∑ i, u i * hsSq (X i + Y i)) - (∑ i, u i * hsSq (X i)) -
        (∑ i, u i * hsSq (Y i))) + t^2 * (∑ i, u i * hsSq (Y i)) := by
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [line_sq]
  ring

theorem Price.cost_line (u : Price) (X Y : Grid A) (t : ℝ) :
    u.cost (X + t • Y) = u.cost X + t * (u.cost (X+Y) - u.cost X - u.cost Y) + t^2 * u.cost Y := by
  have hx := price_sum u.visible (cell X.1) (cell Y.1) t
  have hy := price_sum u.extra (strip X.2) (strip Y.2) t
  have hadd (p : Cell) : cell (X.1 + Y.1) p = cell X.1 p + cell Y.1 p := rfl
  have hs (i : Bit) : strip (X.2 + Y.2) i = strip X.2 i + strip Y.2 i := rfl
  simp only [cost,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,cell_line,strip_line,hadd,hs]
  rw [hx,hy]
  ring

theorem Price.quota_line (u : Price) (c : ℝ) (X Y : Grid A) (t : ℝ) :
    u.quota c (X + t • Y) = u.quota c X +
      t * (u.quota c (X+Y) - u.quota c X - u.quota c Y) + t^2 * u.quota c Y := by
  unfold quota
  rw [u.cost_line,size_line]
  ring

end StrongAdditivity.Binary
