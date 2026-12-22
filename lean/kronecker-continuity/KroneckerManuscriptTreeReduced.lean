import KroneckerManuscriptQuiverDefinitions
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! The manuscript tree condition implies the reduced-walk forest condition. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KroneckerManuscriptTreeReduced
open KroneckerManuscriptQuiverDefinitions KroneckerAbelianCover
open LabeledWalk KroneckerTypedReducedForest

variable {Q : Quiver} (hs : Q.underlyingGraph.IsSimple)

def toWalk {u v : Q.Vert} (p : LabeledWalk Q.source Q.target u v) :
    (Q.underlyingGraph.simpleGraph hs).Walk u v :=
  match p with
  | .nil u => .nil
  | .forward a p => .cons ⟨a,rfl⟩ (toWalk p)
  | .backward a p => .cons ⟨a,Sym2.eq_swap⟩ (toWalk p)

theorem edges_eq {u v : Q.Vert} (p : LabeledWalk Q.source Q.target u v) :
    (toWalk hs p).edges = (labels p).map (fun z => Q.underlyingGraph.boundary z.1) := by
  induction p with
  | nil => rfl
  | forward a p ih => simp only [toWalk,SimpleGraph.Walk.edges_cons,labels,List.map_cons,ih]; rfl
  | backward a p ih => simp only [toWalk,SimpleGraph.Walk.edges_cons,labels,List.map_cons,ih]; rw [Sym2.eq_swap]; rfl

include hs in
theorem adjacent_edges_ne (x y : Q.Edge × Bool)
    (hc : stepEnd Q.source Q.target x = stepStart Q.source Q.target y)
    (hn : x.1 ≠ y.1 ∨ x.2 = y.2) :
    Q.underlyingGraph.boundary x.1 ≠ Q.underlyingGraph.boundary y.1 := by
  intro he
  have ha := hs.2 he
  rcases x with ⟨a,i⟩
  rcases y with ⟨b,j⟩
  change a=b at ha
  subst b
  cases i <;> cases j <;> simp_all [stepEnd,stepStart]
  · exact hs.1 a (Q.source a) (by simp [Quiver.underlyingGraph,hc])
  · exact hs.1 a (Q.source a) (by simp [Quiver.underlyingGraph,hc])

include hs in
theorem reduced_edges_prefix {u v : Q.Vert} (p : LabeledWalk Q.source Q.target u v)
    (x : Q.Edge × Bool) (hx : stepEnd Q.source Q.target x = u)
    (hp : (x::labels p).IsChain (fun x y => x.1 ≠ y.1 ∨ x.2 = y.2)) :
    List.IsChain (· ≠ ·) ((x::labels p).map (fun z => Q.underlyingGraph.boundary z.1)) := by
  induction p generalizing x with
  | nil => simp [labels]
  | forward a p ih =>
    simp only [labels,List.isChain_cons_cons] at hp
    simp only [labels,List.map_cons,List.isChain_cons_cons]
    exact ⟨adjacent_edges_ne hs x (a,true) hx hp.1,ih (a,true) rfl hp.2⟩
  | backward a p ih =>
    simp only [labels,List.isChain_cons_cons] at hp
    simp only [labels,List.map_cons,List.isChain_cons_cons]
    exact ⟨adjacent_edges_ne hs x (a,false) hx hp.1,ih (a,false) rfl hp.2⟩

theorem reduced_edges {u v : Q.Vert} (p : LabeledWalk Q.source Q.target u v)
    (hp : Reduced p) : List.IsChain (· ≠ ·) (toWalk hs p).edges := by
  rw [edges_eq]
  cases p with
  | nil => simp [labels]
  | forward a p => exact reduced_edges_prefix hs p (a,true) rfl hp
  | backward a p => exact reduced_edges_prefix hs p (a,false) rfl hp

theorem reducedForest (hQ : Q.underlyingGraph.IsTree) : ReducedForest Q.toTyped := by
  obtain ⟨hs,ht⟩ := hQ
  intro u p hp
  have hpath := ht.2.isPath_iff_isChain (toWalk hs p) |>.mpr (reduced_edges hs p hp)
  have he := (ht.existsUnique_path u u).unique hpath SimpleGraph.Walk.IsPath.nil
  have hedge := congrArg SimpleGraph.Walk.edges he
  rw [edges_eq] at hedge
  simpa only [SimpleGraph.Walk.edges_nil,List.map_eq_nil_iff] using hedge

end KroneckerManuscriptTreeReduced
