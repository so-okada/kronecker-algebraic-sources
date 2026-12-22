import KroneckerReinekeAcyclicInputs
import KroneckerReinekeWeilGeometry

/-! Stable complex points for the four Euler comparisons.
The coefficient sum uses the bipartite datum of each ordered partition.
The scoped results use the finite support of each compatible cover vector.
All four comparisons are independent of the published identities. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace Reineke.ProjPoints
open KroneckerPublishedModuli KroneckerApplicationScope KroneckerOrdinarySingularEuler
open KroneckerFiniteEnumerationSourceSplit KroneckerCitedGeometry KroneckerWeistApplicationGates
attribute [local instance] Classical.decEq Classical.propDecidable

variable {m a b : ℕ}

theorem partition_euler (P : OrderedPartition m a) (Q : OrderedPartition m b) (h : 0 < a+b) :
    bipartiteEuler P Q =
      chi (Bipartite.partition_nonzero P Q h) (bipartite_acyclic P Q) (bipartite_balanced P Q) :=
  KroneckerHomologyHomeomorphism.euler_eq
    (comparison (Bipartite.partition_nonzero P Q h) (bipartite_acyclic P Q)
      (bipartite_balanced P Q)) _ _

/-- The analytic sum in both coefficient identities, including positive multiples. -/
theorem sum_euler (m : ℕ) (h : 0 < a+b) :
    Acyclic.analyticSum m a b =
      ∑ P : OrderedPartition m a, ∑ Q : OrderedPartition m b,
        chi (Bipartite.partition_nonzero P Q h) (bipartite_acyclic P Q) (bipartite_balanced P Q) := by
  rw [← Acyclic.sum_eq m a b h]
  unfold bipartiteSum
  apply Finset.sum_congr rfl
  intro P _
  apply Finset.sum_congr rfl
  intro Q _
  exact partition_euler P Q h

variable (G : KroneckerScopedModuli.Geometry)

/-- In particular this applies to the Kronecker term at (k*b,k*a) for every k > 0. -/
theorem scoped_euler (D : Datum) [Covered D] (hz : Nonzero D) :
    G.euler D = chi hz (covered_acyclic D) (covered_balanced D) :=
  KroneckerHomologyHomeomorphism.euler_eq
    ((G.comparison D).symm.trans (comparison hz (covered_acyclic D) (covered_balanced D))) _ _

theorem scoped_term_eq (hn : Nonzero (base a b)) (d : (wordCover (base a b)).V →₀ ℕ) :
    KroneckerScopedModuli.localizationTerm G a b d =
      term hn (base_acyclic a b) (base_balanced a b) d := by
  unfold KroneckerScopedModuli.localizationTerm term
  split
  · rename_i hc
    have := coverCovered a b d hc
    exact scoped_euler G _ (Acyclic.support_nonzero hn hc)
  · rfl

theorem scoped_localization_iff (hn : Nonzero (base a b))
    (r : Class (base a b) → (wordCover (base a b)).V →₀ ℕ) :
    (G.euler (base a b) = ∑ᶠ q, KroneckerScopedModuli.localizationTerm G a b (r q)) ↔
      (chi hn (base_acyclic a b) (base_balanced a b) =
       ∑ᶠ q, term hn (base_acyclic a b) (base_balanced a b) (r q)) := by
  have he : (fun q => KroneckerScopedModuli.localizationTerm G a b (r q)) =
      (fun q => term hn (base_acyclic a b) (base_balanced a b) (r q)) :=
    funext fun q => scoped_term_eq G hn (r q)
  rw [scoped_euler G _ hn, he]

theorem scoped_positive_iff (D : Datum) [Covered D] (hz : Nonzero D) :
    (Nonempty (G.space D) → 1 ≤ G.euler D) ↔
      (Nonempty (stablePoints D) → 1 ≤ chi hz (covered_acyclic D) (covered_balanced D)) := by
  rw [scoped_euler G D hz]
  exact imp_congr ((G.comparison D).symm.trans
    (comparison hz (covered_acyclic D) (covered_balanced D))).toEquiv.nonempty_congr Iff.rfl

end Reineke.ProjPoints
