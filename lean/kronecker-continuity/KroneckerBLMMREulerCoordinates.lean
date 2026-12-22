import KroneckerBLMMREulerRefinement
import KroneckerBLMMREulerAxisChart
import KroneckerBLMMRFlagChartCover

/-!
# From simultaneous local convexity to finite good covers

One chart is chosen through each point. At a point in several chart
ranges, require arbitrarily small open neighbourhoods convex in all
of those coordinates. The condition only involves finitely many charts
at a time. Compactness yields a finite refinement in which any meeting
family of patches shares a chart.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags

abbrev Model (r n : ℕ) := (Fin r → ℂ) × (Fin n → ℂ)

structure Coordinates (X : Type) [TopologicalSpace X] where
  r : X → ℕ
  n : X → ℕ
  domain : ∀ i : X, Set (Model (r i) (n i))
  opened : ∀ i, IsOpen (domain i)
  chart : ∀ i, domain i → X
  embedding : ∀ i, Topology.IsOpenEmbedding (chart i)
  centre : ∀ i, i ∈ Set.range (chart i)

variable {X : Type} [TopologicalSpace X]

def Coordinates.InChart (C : Coordinates X) (i : X) (O : Set X) : Prop :=
  O ⊆ Set.range (C.chart i) ∧
    Convex ℝ ((Subtype.val : C.domain i → _) '' (C.chart i ⁻¹' O))

def Coordinates.Small (C : Coordinates X) : Prop :=
  ∀ (x : X) (I : Finset X), (∀ i ∈ I, x ∈ Set.range (C.chart i)) →
    ∀ O : Set X, IsOpen O → x ∈ O →
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ ∀ i ∈ I, C.InChart i U

theorem Coordinates.inter {C : Coordinates X} {i : X} {k : ℕ}
    (U : Fin k → Set X) (s : Finset (Fin k)) (hs : s.Nonempty)
    (h : ∀ j ∈ s, C.InChart i (U j)) : C.InChart i (⋂ j ∈ s, U j) := by
  obtain ⟨j,hj⟩ := hs
  constructor
  · exact fun _ hx => (h j hj).1 (Set.mem_iInter₂.mp hx j hj)
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
    have hh (l : Fin k) (hl : l ∈ s) :
        a • x.val + b • y.val ∈ (Subtype.val : C.domain i → _) '' (C.chart i ⁻¹' U l) :=
      (h l hl).2 ⟨x,Set.mem_iInter₂.mp hx l hl,rfl⟩
        ⟨y,Set.mem_iInter₂.mp hy l hl,rfl⟩ ha hb hab
    obtain ⟨z,hz,he⟩ := hh j hj
    refine ⟨z,?_,he⟩
    change C.chart i z ∈ ⋂ l ∈ s, U l
    apply Set.mem_iInter₂.mpr
    intro l hl
    obtain ⟨z',h',he'⟩ := hh l hl
    exact (show z' = z from Subtype.ext (he'.trans he.symm)) ▸ h'

theorem Coordinates.InChart.contractible {C : Coordinates X} {i : X} {O : Set X}
    (h : C.InChart i O) (hn : O.Nonempty) : ContractibleSpace O := by
  obtain ⟨e⟩ := embedding_patch (C.embedding i).isEmbedding O h.1
  let p := (C.opened i).isOpenEmbedding_subtypeVal.isEmbedding.homeomorphImage
    (C.chart i ⁻¹' O)
  obtain ⟨x,hx⟩ := hn
  let := h.2.contractibleSpace ⟨(p (e ⟨x,hx⟩)).val,(p (e ⟨x,hx⟩)).property⟩
  exact (e.trans p).contractibleSpace

variable [CompactSpace X] [T2Space X]

theorem Coordinates.Small.refine {C : Coordinates X} (h : C.Small)
    (D : X → Set X) (hd : ∀ x, IsOpen (D x)) (hm : ∀ x, x ∈ D x) :
    ∃ (k : ℕ) (U : Fin k → Set X), (∀ i, IsOpen (U i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧
      (∀ i, ∃ x K, U i ⊆ K ∧ IsCompact K ∧ K ⊆ D x) ∧
      ∀ s : Finset (Fin k), s.Nonempty → (⋂ j ∈ s, U j : Set X).Nonempty →
        ∃ i : X, C.InChart i (⋂ j ∈ s, U j) := by
  obtain ⟨k,U,ho,hc,hk,hi⟩ := finite_refinement (fun i => Set.range (C.chart i)) C.InChart
    (fun i => (C.embedding i).isOpen_range) C.centre h D hd hm
  refine ⟨k,U,ho,hc,hk,?_⟩
  intro s hs hn
  obtain ⟨i,hp⟩ := hi s hs hn
  exact ⟨i,Coordinates.inter U s hs hp⟩

theorem Coordinates.Small.fine {C : Coordinates X} (h : C.Small) : FineCovers X := by
  intro D hd hm
  obtain ⟨k,U,ho,hc,hk,hi⟩ := h.refine D hd hm
  refine ⟨⟨k,U,ho,hc,?_⟩,hk⟩
  intro s hs
  by_cases hn : (⋂ j ∈ s, U j : Set X).Nonempty
  · obtain ⟨i,hp⟩ := hi s hs hn
    exact Or.inr (hp.contractible hn)
  · exact Or.inl ⟨fun x => hn ⟨x.val,x.property⟩⟩

end BLMMRPrimitive.Flags
end
