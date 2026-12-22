import KroneckerReinekeBipartiteBundle
import KroneckerFiniteCoefficientIntegration

/-! The ordered partitions and ordinary Euler characteristics from
the complete bipartite coefficient formula. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Reineke.Bipartite
open KroneckerPublishedModuli KroneckerFiniteEnumerationSourceSplit
open KroneckerOrdinarySingularEuler Reineke.Coordinates
attribute [local instance] Classical.decEq Classical.propDecidable

variable {m a b : ℕ} (P : OrderedPartition m a) (Q : OrderedPartition m b)

def dims (P : OrderedPartition m a) : Dim m := fun i => (P.val i).val

theorem total_dims : total (dims P) = a := P.property

theorem datum_eq : data (dims Q) (dims P) = bipartiteDatum P Q := by
  unfold data
  rw [total_dims,total_dims]
  rfl

theorem partition_visible (M : Matrices (bipartiteDatum P Q)) : King.Visible M := by
  revert M
  rw [← datum_eq]
  exact visible

theorem partition_separates : SeparatesSemistable (bipartiteDatum P Q) := by
  rw [← datum_eq]
  exact separates _ _

theorem partition_nonzero (h : 0 < a+b) : Nonzero (bipartiteDatum P Q) := by
  rw [← datum_eq]
  apply nonzero
  rw [total_dims,total_dims,Nat.add_comm]
  exact h

def partitionPresentation (h : 0 < a+b) :
    Presentation (bipartiteDatum P Q) (King.moduli (bipartiteDatum P Q)) :=
  King.gitPresentation (partition_nonzero P Q h) (bipartite_acyclic P Q)
    (bipartite_balanced P Q) (partition_visible P Q) (partition_separates P Q)

theorem partition_principal (h : 0 < a+b) :
    Bundle.Principal (bipartiteDatum P Q) (partitionPresentation P Q h).project :=
  Bundle.principal _ (partition_nonzero P Q h)

def partitionComparison (h : 0 < a+b) :
    canonical (bipartiteDatum P Q) ≃ₜ King.moduli (bipartiteDatum P Q) :=
  KroneckerPublishedModuli.Presentation.comparison (partitionPresentation P Q h)

theorem partition_admissible (h : 0 < a+b) :
    Admissible (King.moduli (bipartiteDatum P Q)) :=
  (euler_transfer (partitionPresentation P Q h) (canonical_finite _)).choose

theorem partition_euler (h : 0 < a+b) :
    bipartiteEuler P Q =
      ordinaryEuler (King.moduli (bipartiteDatum P Q)) (partition_admissible P Q h) :=
  KroneckerHomologyHomeomorphism.euler_eq (partitionComparison P Q h) _ _

theorem sum_euler (m : ℕ) (h : 0 < a+b) :
    bipartiteSum m a b =
      ∑ P : OrderedPartition m a, ∑ Q : OrderedPartition m b,
        ordinaryEuler (King.moduli (bipartiteDatum P Q)) (partition_admissible P Q h) := by
  unfold bipartiteSum
  apply Finset.sum_congr rfl
  intro P _
  apply Finset.sum_congr rfl
  intro Q _
  exact partition_euler P Q h

end Reineke.Bipartite
