import KroneckerBLMMREulerGeometry
import KroneckerBLMMREulerReverse
import KroneckerBLMMRFlagComparison

/-!
# A wall computation using charts and the two normal bundles

The same open quotient is used on both sides. At an empty factor we
require only that both differences are empty. The nonempty case uses
the two projective bundles with the actual extension dimensions.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open KingWalterExperiment KroneckerScopedModuli KroneckerOrdinarySingularEuler Module

variable {m : ℕ} {S T L : Finset Label} {w : Label → ℚ} {c : ℚ}

theorem ComplexTube.open_euler {X A W : Type} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace W] {a : ℤ} (t : ComplexTube X A W) (hx : Admissible (TopCat.of X))
    (ha : HasEuler A a) : ∃ w : ℤ, HasEuler W w := by
  have ho := t.punctured.euler ha (punctured_euler t.rank)
  have hc : ∀ x : X, x ∈ t.U ∨ x ∈ t.V := by
    intro x
    change x ∈ t.U ∪ t.V
    rw [t.cover]
    exact Set.mem_univ _
  have hv := admissible_open_piece (TopCat.of X) t.U t.V t.openU t.openV hc hx ho.choose
  exact ⟨ordinaryEuler _ hv,transfer_euler t.outside.symm ⟨hv,rfl⟩⟩

def BundleCharts (U : Set (Blocks m S S)) (V : Set (Blocks m T T))
    (P N : Set (Blocks m (S ∪ T) (S ∪ T))) (neighbourhoods : Prop) : Prop :=
  ∃ A ∈ U, ∃ C ∈ V,
    Nonempty (GoodAtlas (orbit U)) ∧
    LocalProduct (baseSpace U V) (orbit P) (lines (finrank ℂ (ExtensionSpace A C))) ∧
    LocalProduct (baseSpace U V) (orbit N) (lines (finrank ℂ (ExtensionSpace C A))) ∧
    neighbourhoods

def ExtensionCharts (U : Set (Blocks m S S)) (V : Set (Blocks m T T))
    (P N : Set (Blocks m (S ∪ T) (S ∪ T))) (neighbourhoods : Prop) : Prop :=
  ((U = ∅ ∨ V = ∅) ∧ P = ∅ ∧ N = ∅) ∨
    BundleCharts U V P N neighbourhoods

def WallCharts (U : Set (Blocks m S S)) (V : Set (Blocks m T T))
    (X Y : Set (Blocks m (S ∪ T) (S ∪ T))) : Prop :=
  ExtensionCharts U V (X \ Y) (Y \ X)
    (Nonempty (ComplexTube (orbit X) (orbit (X \ Y)) (orbit (X ∩ Y))) ∧
      Nonempty (ComplexTube (orbit Y) (orbit (Y \ X)) (orbit (X ∩ Y))))

theorem WallCharts.local_loci (G : Geometry) (hw : Decreasing L w) (tie : Tied L w c S T)
    {X Y : Set (Blocks m (S ∪ T) (S ∪ T))}
    (h : WallCharts (locus m w c S) (locus m w c T) X Y)
    (hv : Admissible (orbit (locus m w c T))) (hY : Admissible (orbit Y)) :
    Admissible (orbit X) ∧ LocalLoci m S T (orbitEuler Y) (orbitEuler X)
      (orbitEuler (locus m w c S)) (orbitEuler (locus m w c T)) := by
  unfold WallCharts ExtensionCharts at h
  rcases h with ⟨hz,hX,hYX⟩ | ⟨A,hA,C,hC,⟨u⟩,bp,bn,⟨tp⟩,⟨tn⟩⟩
  · have he : X = Y := Set.Subset.antisymm (Set.sdiff_eq_empty.mp hX) (Set.sdiff_eq_empty.mp hYX)
    refine ⟨by rw [he]; exact hY, Or.inl ⟨?_,congrArg orbitEuler he⟩⟩
    rcases hz with hz | hz
    · rw [hz,orbitEuler_empty,zero_mul]
    · rw [hz,orbitEuler_empty,mul_zero]
  · obtain ⟨x,hx⟩ := u.finite_euler
    let y := ordinaryEuler _ hv
    have hy : HasEuler (orbit (locus m w c T)) y := ⟨hv,rfl⟩
    have hb : HasEuler (baseSpace (locus m w c S) (locus m w c T)) (x*y) :=
      u.prod_euler hx hy
    obtain ⟨e,he⟩ := tn.open_euler hY (bn.euler hb (lines_euler G _))
    have hp := tp.euler (bp.euler hb (lines_euler G _)) he
    have hn := tn.euler (bn.euler hb (lines_euler G _)) he
    obtain ⟨θ,hθ⟩ := common_parameter (m := m) hw c (slope w c S)
    refine ⟨hp.choose, Or.inr ⟨θ,A,C,e,(hθ S tie.1 rfl A).mpr hA,
      (hθ T tie.2.1 tie.2.2.2.symm C).mpr hC,?_,?_⟩⟩
    · rw [orbitEuler_of_hasEuler hp,orbitEuler_of_hasEuler hx,orbitEuler_of_hasEuler hy,mul_assoc]
    · rw [orbitEuler_of_hasEuler hn,orbitEuler_of_hasEuler hx,orbitEuler_of_hasEuler hy,mul_assoc]

end BLMMRPrimitive.Flags
end
