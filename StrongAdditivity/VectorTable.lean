import StrongAdditivity.RootSpectrum
import StrongAdditivity.TwoSlots
import StrongAdditivity.SmallReduction

/-! # Reading the three statistics of a pure-state coefficient array -/

noncomputable section
namespace StrongAdditivity.Columns
open Set Filter Topology

open Bloch Binary Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {A B J : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype J] [DecidableEq J]

def table (y : PureVector ((Bit × J) × (A × B))) (j : J) : Block A B :=
  Matrix.of fun u b => y.amp ((u.1,j),u.2,b)

variable (y : PureVector ((Bit × J) × (A × B)))

theorem table_strip (i : Bit) (j : J) : strip (table y j) i = blocks y (i,j) := rfl

theorem table_mass (i : Bit) (j : J) :
    blockMass (table y j) i = outcome y (i,j) := by
  rw [blockMass,table_strip,hsSq,Matrix.trace_mul_comm]
  exact block_weight y (i,j)

theorem table_vector :
    entropySum (∑ j, vector (table y j)) = -ent (rootKet (outcome y)) := by
  simp only [vector,table_mass]
  exact root_entropy _

theorem table_offset : ∑ j, offset (table y j) = retained y := by
  have he (i : Bit) (j : J) : G (strip (table y j) i) =
      phi (outcome y (i,j)) - outcome y (i,j) * ent (branch y (i,j)) := G_branch y (i,j)
  simp only [offset,he,table_mass,sub_sub_cancel,retained,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rfl

theorem table_entropy :
    G (array (table y)) = -entropy (groupPairs y.state).marginalA := by
  unfold groupPairs
  rw [← PureVector.reindex_state]
  exact G_unit (y.reindex (Equiv.prodProdProdComm Bit J A B))

end StrongAdditivity.Columns
