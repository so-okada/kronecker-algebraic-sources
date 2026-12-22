import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Product

/-! A graph in a product with simply connected second factor detects
all path classes up to vertical transport at the two endpoints. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace KingWalterExperiment
open CategoryTheory

/-- The graph of the distinguished projective point in the full fixed
integration fiber. -/
def incidenceGraphPoint {Y T : Type} [TopologicalSpace Y] [TopologicalSpace T]
    (u : C(Y,T)) : C(Y,Y × T) :=
  ⟨fun x => (x,u x),continuous_id.prodMk u.continuous⟩

variable {Y T : Type} [TopologicalSpace Y] [TopologicalSpace T]

theorem graphPath_first (u : C(Y,T)) {x y : FundamentalGroupoid Y} (f : x ⟶ y) :
    (FundamentalGroupoid.map (ContinuousMap.fst : C(Y × T,Y))).map
      ((FundamentalGroupoid.map (incidenceGraphPoint u)).map f) = f := by
  induction f using Path.Homotopic.Quotient.ind with
  | mk γ =>
    have h : (γ.map (incidenceGraphPoint u).continuous).map continuous_fst = γ := by
      ext t
      rfl
    exact congrArg Path.Homotopic.Quotient.mk h

variable [SimplyConnectedSpace T]

theorem productPath_ext {x y : FundamentalGroupoid (Y × T)} (f g : x ⟶ y)
    (h : (FundamentalGroupoid.map (ContinuousMap.fst : C(Y × T,Y))).map f =
      (FundamentalGroupoid.map (ContinuousMap.fst : C(Y × T,Y))).map g) : f = g := by
  obtain ⟨⟨a,b⟩⟩ := x
  obtain ⟨⟨c,d⟩⟩ := y
  change Path.Homotopic.projLeft f = Path.Homotopic.projLeft g at h
  have h' : Path.Homotopic.projRight f = Path.Homotopic.projRight g := Subsingleton.elim _ _
  exact (Path.Homotopic.prod_projLeft_projRight f).symm.trans
    ((congrArg₂ Path.Homotopic.prod h h').trans (Path.Homotopic.prod_projLeft_projRight g))

def graphVertical (u : C(Y,T)) (x : Y × T) :
    FundamentalGroupoid.mk (incidenceGraphPoint u x.1) ⟶ FundamentalGroupoid.mk x :=
  Path.Homotopic.prod (Path.Homotopic.Quotient.refl x.1)
    (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (u x.1) x.2))

theorem graphVertical_first (u : C(Y,T)) (x : Y × T) :
    (FundamentalGroupoid.map (ContinuousMap.fst : C(Y × T,Y))).map
      (graphVertical u x) = 𝟙 (FundamentalGroupoid.mk x.1) :=
  Path.Homotopic.projLeft_prod (Path.Homotopic.Quotient.refl x.1)
    (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (u x.1) x.2))

theorem graphVertical_graph (u : C(Y,T)) (y : Y) :
    graphVertical u (incidenceGraphPoint u y) =
      𝟙 (FundamentalGroupoid.mk (incidenceGraphPoint u y)) := by
  apply productPath_ext
  exact graphVertical_first u (incidenceGraphPoint u y)

theorem graphVertical_naturality (u : C(Y,T)) {x y : FundamentalGroupoid (Y × T)}
    (f : x ⟶ y) :
    graphVertical u x.as ≫ f =
      (FundamentalGroupoid.map (incidenceGraphPoint u)).map
        ((FundamentalGroupoid.map (ContinuousMap.fst : C(Y × T,Y))).map f) ≫
          graphVertical u y.as := by
  apply productPath_ext
  erw [Functor.map_comp,Functor.map_comp,graphVertical_first,graphPath_first,
    graphVertical_first,Category.id_comp,Category.comp_id]

end KingWalterExperiment
