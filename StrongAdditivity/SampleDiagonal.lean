import StrongAdditivity.GaugeFrame
import StrongAdditivity.PathDiagonal
import StrongAdditivity.SampleLimit

/-! # Diagonal limits of the near-extremizing samples on one cycle -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {I : Type} [Fintype I] {s : DecayScale}
open Filter Topology

omit [∀ j, DecidableEq (A j)] in
theorem fast_tuple_distance {X Y : (j : ℕ) → I → CMatrix (A j)}
    (h : ∀ i, s.Near (fun j => X j i) (fun j => Y j i)) :
    Tendsto (fun j => tupleMass (X j - Y j)) atTop (𝓝 0) := by
  have he (i : I) : s.Fast (fun j => HS ((X j - Y j) i) ^ 2) := by
    simp only [sq]
    exact DecayScale.Fast.mul (h i) (h i)
  simpa only [tupleMass_eq] using (DecayScale.Fast.sum he).tendsto

namespace Regulation.Samples
variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    [DecidableEq I] [DecidableEq E] [Nonempty I]

theorem Hypotheses.diagonal_limit (h : w.Hypotheses) {a : ℝ} (ha : CycleData u K C a) :
    w.DiagonalLimit := by
  let o := Classical.arbitrary I
  obtain ⟨L,R,M,hl,hr,h₁,h₂,hm,he⟩ := h.path_image o
  obtain ⟨Z,U,hz,hd⟩ := h.product_diagonal hm
  choose z hdiag using hd
  let W := fun j => changeBlocks (coordinate L U j) (coordinate R U j) (w j).Y
  have hg (j : ℕ) := coordinate_gauge (u := u) hl hr h₁ h₂ U j
  refine ⟨W,fun j b i => z i j b,fun j => (hg j).mass _,fun j => (hg j).score _ ha _,?_⟩
  apply fast_tuple_distance (s := w.scale)
  intro i
  exact coordinate_near L R w.block U i ((he i).trans (hz i)) (hdiag i)

end Regulation.Samples
end StrongAdditivity
