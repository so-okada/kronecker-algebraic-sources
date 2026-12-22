import KingWalterPoles
import KingWalterComplexPath

/-! Restrictions of the punctured sum and its sections to arbitrary
subsets of the base, with fixed coordinates on each individual fiber. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

variable {Z V ι : Type} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : VectorBundleCore ℂ Z V ι)

def poleOver (U : Set Z) : Set (poleSpace A) := poleProjection A ⁻¹' U

def poleAt (x : Z) : TopCat.of (suspendedFiber V) ⟶ poleSpace A := by
  have hc : Continuous (fun v : V => (⟨x,v⟩ : A.TotalSpace)) :=
    A.toFiberBundleCore.continuous_totalSpaceMk x
  exact TopCat.ofHom ⟨fun p => ⟨(⟨x,p.val.1⟩,p.val.2),p.property⟩,
    ((hc.comp continuous_subtypeVal.fst).prodMk continuous_subtypeVal.snd).subtype_mk _⟩

def poleAtOver (U : Set Z) (x : U) :
    TopCat.of (suspendedFiber V) ⟶ TopCat.of (poleOver A U) :=
  TopCat.ofHom ⟨fun p => ⟨poleAt A x.val p,x.property⟩,
    (poleAt A x.val).hom.continuous.subtype_mk _⟩

def southPoint (V : Type) [NormedAddCommGroup V] : suspendedFiber V :=
  ⟨(0,-1),Or.inr (neg_ne_zero.mpr one_ne_zero)⟩

def southOver (U : Set Z) : TopCat.of U ⟶ TopCat.of (poleOver A U) :=
  TopCat.ofHom ⟨fun x => ⟨poleMap A (-1) (neg_ne_zero.mpr one_ne_zero) x.val,x.property⟩,
    ((poleMap A (-1) (neg_ne_zero.mpr one_ne_zero)).hom.continuous.comp
      continuous_subtypeVal).subtype_mk _⟩

def baseOver (U : Set Z) : TopCat.of (poleOver A U) ⟶ TopCat.of U :=
  TopCat.ofHom ⟨fun p => ⟨poleProjection A p.val,p.property⟩,
    ((poleProjection A).hom.continuous.comp continuous_subtypeVal).subtype_mk _⟩

def poleFrame (i : ι) (x : Z) (hx : x ∈ A.baseSet i) : V ≃ₗ[ℂ] V where
  toFun := A.coordChange (A.indexAt x) i x
  invFun := A.coordChange i (A.indexAt x) x
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv v := (A.coordChange_comp _ _ _ x
    ⟨⟨A.mem_baseSet_at x,hx⟩,A.mem_baseSet_at x⟩ v).trans
      (A.coordChange_self _ x (A.mem_baseSet_at x) v)
  right_inv v := (A.coordChange_comp _ _ _ x
    ⟨⟨hx,A.mem_baseSet_at x⟩,hx⟩ v).trans (A.coordChange_self _ x hx v)

def fiberValue (U : Set Z) {n : ℕ}
    (μ : Dual ℚ (Homology (TopCat.of (suspendedFiber V)) n))
    (a : Dual ℚ (Homology (TopCat.of (poleOver A U)) n)) : Prop :=
  ∀ x : U, ∀ z, a (inducedQ (poleAtOver A U x) n z) = μ z

def extendsFiber (U : Set Z) {n : ℕ}
    (μ : Dual ℚ (Homology (TopCat.of (suspendedFiber V)) n)) : Prop :=
  ∃ a, fiberValue A U μ a

end KingWalterExperiment
