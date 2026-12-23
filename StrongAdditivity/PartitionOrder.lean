import StrongAdditivity.RootTranslation
import StrongAdditivity.ScaledSequence

/-! # Comparison of a logarithmic block weight to the original roots -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Frequency IntegralProbe Filter
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i k l : I} {τ σ : ℕ → ℝ} {P Q : SeqMat w.Sizes} {m : LinkKind} {a b c : ℝ}
variable {v d e f g : I} {n : ℕ}

namespace TreeFrame
variable (T : w.TreeFrame v) (t : ℕ → ℝ)

theorem partition_eq (j : ℕ) :
    T.partition t j = rootGrid (T.basis v j) (eigD (w.block v j)) (mesh w j) (t j) := rfl

theorem mesh_pos (w : u.Samples K C) (j : ℕ) : 0 < mesh w j :=
  Real.sqrt_pos.mpr (w.scale.pos j)

theorem partition_fixed : (T.partition t).pin (T.H v) = T.H v :=
  funext fun j => (T.partition t j).cut_diag (T.root_diag v j)

theorem partition_bounds (j : ℕ) :
    let D := (T.partition t).rounded j
    D ≤ T.H v j ∧ T.H v j ≤ Real.exp (mesh w j/2) • D :=
  rootGrid_order (eig_pos (w.block_unit v j)) (mesh_pos w j) (T.root_diag v j) (t j)

theorem partition_square (j : ℕ) :
    let D := (T.partition t).rounded j
    D * D ≤ T.H v j * T.H v j ∧
      T.H v j * T.H v j ≤ Real.exp (mesh w j) • (D * D) :=
  rootGrid_square (eig_pos (w.block_unit v j)) (mesh_pos w j) (T.root_diag v j) (t j)

theorem partition_mass (j : ℕ) :
    HS ((T.partition t).rounded j) ≤ HS (T.H v j) := by
  apply le_of_sq_le_sq _ (HS_nonneg _)
  have he : (T.H v j)ᴴ = T.H v j := congrFun (T.H_self v) j
  have hd : ((T.partition t).rounded j)ᴴ = (T.partition t).rounded j :=
    (T.partition t j).round_adj
  rw [HS_sq,HS_sq,hsSq,hsSq,he,hd]
  exact trace_mono_re (T.partition_square t j).1

theorem partition_lo : w.scale.SquareLE (T.partition t).rounded (T.H v) := by
  refine ⟨(T.partition t).rounded_adj,T.H_self v,_,DecayScale.Moderate.const _ 1,
    fun _ => zero_le_one,fun j => ?_⟩
  rw [one_smul]
  exact (T.partition_square t j).1

theorem partition_hi : w.scale.SquareLE (T.H v) (T.partition t).rounded := by
  have he : w.scale.Moderate (fun j => Real.exp (mesh w j)) := by
    apply (DecayScale.Moderate.const _ (Real.exp 1)).of_bound
    exact Eventually.of_forall fun j => (abs_of_pos (Real.exp_pos _)).trans_le
      (Real.exp_le_exp.mpr (Real.sqrt_le_one.mpr (w.scale.small j)))
  exact ⟨T.H_self v,(T.partition t).rounded_adj,_,he,fun _ => (Real.exp_pos _).le,
    fun j => (T.partition_square t j).2⟩

theorem compare_root (i : I) : w.scale.SquareLE (T.H i) (T.H v) := by
  refine ⟨T.H_self i,T.H_self v,_,((DecayScale.Moderate.inv_scale w.scale).sqrt.pow (Fintype.card I - 1)).pow 2,
    fun _ => sq_nonneg _,fun j => ?_⟩
  rw [T.H_sq,T.H_sq]
  exact (T.globalcomp i j).1

end TreeFrame

end StrongAdditivity.Regulation.Samples
