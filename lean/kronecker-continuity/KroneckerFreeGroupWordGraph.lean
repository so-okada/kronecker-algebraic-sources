import KroneckerGraphColorWords
import Mathlib.GroupTheory.FreeGroup.Reduce

/-! Definition 7.69 (`def:word-cover-projection`, p. 153). See Weist [22, Section 3.4].
In the underlying undirected graph, `false` and `true` record the two vertex types.
Reduced signed color lists give uniqueness of simple paths and hence acyclicity.
The graph need not be connected. -/

noncomputable section
set_option autoImplicit false

namespace KroneckerFreeGroupWordGraph
open SimpleGraph KroneckerReducedColorWords KroneckerGraphColorWords

abbrev Vertex := Bool × FreeGroup Color

def step (c : Color) (v : Vertex) : Vertex :=
  (!v.1, v.2 * if v.1 then (FreeGroup.of c)⁻¹ else FreeGroup.of c)

theorem step_involution (c : Color) (v : Vertex) : step c (step c v) = v := by
  rcases v with ⟨b,w⟩
  cases b <;> simp [step, mul_assoc]

theorem step_ne (c : Color) (v : Vertex) : step c v ≠ v := by
  intro h
  have hb := congrArg Prod.fst h
  cases v.1 <;> simp [step] at hb

theorem step_color_injective (v : Vertex) : Function.Injective (fun c => step c v) := by
  intro c d h
  have hw := mul_left_cancel (congrArg Prod.snd h)
  cases hb : v.1
  · exact FreeGroup.of_injective (by simpa [step,hb] using hw)
  · apply FreeGroup.of_injective
    exact inv_injective (by simpa [step,hb] using hw)

def graph : SimpleGraph Vertex where
  Adj u v := ∃ c, step c u = v
  symm := by
    constructor
    rintro u v ⟨c,rfl⟩
    exact ⟨c,step_involution c u⟩
  loopless := by
    constructor
    rintro v ⟨c,h⟩
    exact step_ne c v h

def coloring : EdgeColoring graph where
  color h := h.choose
  symm := by
    intro u v h
    apply step_color_injective v
    exact h.symm.choose_spec.trans ((step_involution h.choose u).symm.trans
      (congrArg (step h.choose) h.choose_spec))
  proper := by
    intro u v w h k hc
    exact h.choose_spec.symm.trans (hc ▸ k.choose_spec)

theorem color_step {u v : Vertex} (h : graph.Adj u v) :
    step (coloring.color h) u = v := h.choose_spec

def signed (b : Bool) : List Color → List (Color × Bool)
  | [] => []
  | c :: l => (c,!b) :: signed (!b) l

@[simp] theorem signed_fst (b : Bool) (l : List Color) :
    (signed b l).map Prod.fst = l := by
  induction l generalizing b with
  | nil => rfl
  | cons c l ih => simp [signed,ih]

theorem signed_reduced (b : Bool) {l : List Color} (h : Reduced l) :
    FreeGroup.IsReduced (signed b l) := by
  induction l generalizing b with
  | nil => exact List.isChain_nil
  | cons c l ih =>
    cases l with
    | nil => exact List.isChain_singleton _
    | cons d l =>
      refine List.isChain_cons_cons.mpr ⟨?_,ih (!b) (reduced_tail h)⟩
      intro hcd
      exact False.elim ((List.isChain_cons_cons.mp h).1 hcd)

theorem mk_signed_cons (b : Bool) (c : Color) (l : List Color) :
    FreeGroup.mk (signed b (c :: l)) =
      (if b then (FreeGroup.of c)⁻¹ else FreeGroup.of c) *
        FreeGroup.mk (signed (!b) l) := by
  cases b <;> simp [signed, FreeGroup.of, FreeGroup.inv_mk,
    FreeGroup.invRev, FreeGroup.mul_mk]

theorem walk_coordinate {u v : Vertex} (p : graph.Walk u v) :
    u.2 * FreeGroup.mk (signed u.1 (colors coloring p)) = v.2 := by
  induction p with
  | nil => exact mul_one _
  | @cons u v z h p ih =>
    rw [colors,mk_signed_cons,←mul_assoc]
    have hs := color_step h
    have hv := congrArg Prod.snd hs
    have hb := congrArg Prod.fst hs
    change u.2 * (if u.1 then (FreeGroup.of (coloring.color h))⁻¹
      else FreeGroup.of (coloring.color h)) = v.2 at hv
    change (!u.1) = v.1 at hb
    rw [hv,hb]
    exact ih

theorem graph_acyclic : graph.IsAcyclic := by
  apply isAcyclic_iff_subsingleton_path.mpr
  intro u v
  refine ⟨fun p q => ?_⟩
  apply Subtype.ext
  apply walk_eq_of_colors coloring
  have he : FreeGroup.mk (signed u.1 (colors coloring p.val)) =
      FreeGroup.mk (signed u.1 (colors coloring q.val)) :=
    mul_left_cancel ((walk_coordinate p.val).trans (walk_coordinate q.val).symm)
  have hp := signed_reduced u.1 (path_colors_reduced coloring p.val p.property)
  have hq := signed_reduced u.1 (path_colors_reduced coloring q.val q.property)
  have hw := congrArg FreeGroup.toWord he
  rw [FreeGroup.toWord_mk,hp.reduce_eq,FreeGroup.toWord_mk,hq.reduce_eq] at hw
  simpa only [signed_fst] using congrArg (List.map Prod.fst) hw

end KroneckerFreeGroupWordGraph
