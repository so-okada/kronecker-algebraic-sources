import KroneckerBLMMRSmoothSmall
import KroneckerBLMMRFlagIncidenceAxis

/-!
# Convex chart intersections for a closed complex submanifold

Use charts with a coordinate subspace along the closed piece, and
charts contained in its complement elsewhere. A patch in the
complement has an empty closed part even in ambient dimension zero.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace BLMMRPrimitive.Flags
open Topology

variable {E V X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace X]
    {D : Set E} {q : D → X} {Z : Set X} {i : X}

theorem OrbitChart.avoid (P : OrbitChart q i) (H : OrbitEquations V q)
    (hz : IsClosed Z) (hi : i ∉ Z) :
    ∃ C : OrbitChart q i, ∀ y, C.chart y ∉ Z := by
  let U := (Subtype.val : P.domain → _) '' (P.chart ⁻¹' Zᶜ)
  have ho : IsOpen U := P.opened.isOpenMap_subtypeVal _
    (hz.isOpen_compl.preimage (P.embedding H).continuous)
  have hs : U ⊆ P.domain := by
    rintro _ ⟨y,_,rfl⟩
    exact y.property
  obtain ⟨u,hu⟩ := P.through
  have hmem : u.val ∈ U := ⟨u,show P.chart u ∉ Z by rw [show P.chart u = i from hu]; exact hi,rfl⟩
  let C : OrbitChart q i :=
    ⟨P.r,P.n,U,ho,P.lift,P.smooth,P.patch,P.isOpen_patch,P.sub,
      fun y h => P.into y (hs h),P.read,P.analytic,
      fun z h y => P.detects z h ⟨y.val,hs y.property⟩,⟨⟨u.val,hmem⟩,hu⟩⟩
  refine ⟨C,?_⟩
  rintro ⟨y,hy⟩
  change y ∈ U at hy
  obtain ⟨p,hp,rfl⟩ := hy
  exact hp

theorem AxisAt.coordinates [FiniteDimensional ℂ E] (h : AxisAt q Z)
    (H : OrbitEquations V q) (hz : IsClosed Z) :
    ∃ C : Coordinates X, C.Small ∧ ∀ i,
      (∀ p, C.chart i p ∈ Z ↔ p.val.2 = 0) ∨ (∀ p, C.chart i p ∉ Z) := by
  have hchoose (i : X) : ∃ P : OrbitChart q i,
      (∀ p, P.chart p ∈ Z ↔ p.val.2 = 0) ∨ (∀ p, P.chart p ∉ Z) := by
    by_cases hi : i ∈ Z
    · obtain ⟨P,hP⟩ := h i hi
      exact ⟨P,Or.inl hP⟩
    · obtain ⟨Q⟩ := H.chart_exists i
      obtain ⟨P,hP⟩ := Q.avoid H hz hi
      exact ⟨P,Or.inr hP⟩
  choose P hp using hchoose
  exact ⟨H.coordinates P,H.simultaneous P,hp⟩

variable {A W : Type} [TopologicalSpace A] [TopologicalSpace W] {a : A → X} {v : W → X}

private theorem outside (hv : IsEmbedding v) (hc : Set.range a = (Set.range v)ᶜ)
    {C : Coordinates X} {O : Set X} (hu : C.InChart i O) (hn : O.Nonempty)
    (hz : ∀ p, C.chart i p ∉ Set.range a) : AdaptedPatch a v O := by
  have hm : O ⊆ (Set.range a)ᶜ := by
    intro x hx
    obtain ⟨p,rfl⟩ := hu.1 hx
    exact hz p
  have he : IsEmpty (a ⁻¹' O : Set A) := ⟨fun z => hm z.property ⟨z.val,rfl⟩⟩
  rw [hc,compl_compl] at hm
  obtain ⟨e⟩ := embedding_patch hv O hm
  let := hu.contractible hn
  exact Or.inr (Or.inl ⟨this,he,e.symm.contractibleSpace⟩)

theorem AxisAt.cover [FiniteDimensional ℂ E] [CompactSpace X] [T2Space X]
    (h : AxisAt q (Set.range a)) (H : OrbitEquations V q) (ha : IsClosedEmbedding a)
    (hv : IsOpenEmbedding v) (hc : Set.range a = (Set.range v)ᶜ) :
    AdaptedCover X A W := by
  obtain ⟨C,hC,hz⟩ := h.coordinates H (by rw [hc]; exact hv.isOpen_range.isClosed_compl)
  obtain ⟨k,U,hu,hcov,_,hi⟩ := hC.refine (fun _ => Set.univ) (fun _ => isOpen_univ)
    (fun _ => Set.mem_univ _)
  have had (s : Finset (Fin k)) (hsn : s.Nonempty) :
      AdaptedPatch a v (⋂ j ∈ s, U j : Set X) := by
    by_cases hn : (⋂ j ∈ s, U j : Set X).Nonempty
    · obtain ⟨i,hinc⟩ := hi s hsn hn
      rcases hz i with haxis | hout
      · have hop : IsOpen (⋂ j ∈ s, U j : Set X) := by
          rw [show (⋂ j ∈ s, U j : Set X) = ⋂ j : s, U j.val by
            ext x
            exact ⟨fun h => Set.mem_iInter.mpr fun j => Set.mem_iInter₂.mp h j.val j.property,
              fun h => Set.mem_iInter₂.mpr fun j hj => Set.mem_iInter.mp h ⟨j,hj⟩⟩]
          exact isOpen_iInter_of_finite fun j => hu j.val
        exact (axis_chart_on (C.opened i) (C.chart i) (C.embedding i) ha.isEmbedding
          hv.isEmbedding hc haxis hop hinc.1 hinc.2).adapted
      · exact outside hv.isEmbedding hc hinc hn hout
    · rw [Set.not_nonempty_iff_eq_empty.mp hn]
      exact (ConvexPatch.empty _ _).adapted
  let G : GoodAtlas X := ⟨k,U,hu,hcov,by
    intro s hs
    rcases had s hs with h | h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
    · exact Or.inr h.1⟩
  exact ⟨a,v,G,ha.continuous,hv.continuous,had⟩

end BLMMRPrimitive.Flags
end
