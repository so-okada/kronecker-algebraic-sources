import KroneckerBLMMRFlagIncidenceNear
import KroneckerBLMMRFlagOrbitPieces
import KroneckerBLMMRSmoothFlag
import KroneckerBLMMRSmoothStratum

/-!
# Local equations of the changed locus in the chamber quotient

The projective family gives a triangular representative at which
nearby changed orbits have nearby triangular representatives. The
tangent calculation allows the transverse projection to preserve
this same linear space. Thus the changed locus is a complex
submanifold in the analytic orbit charts, in either orientation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace BLMMRPrimitive.Flags
open Topology Filter

private theorem near_range {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    {e : A → X} (he : IsClosedEmbedding e) {P : X → Prop} {z : A}
    (h : ∀ᶠ a in 𝓝 z, P (e a)) :
    ∀ᶠ x in 𝓝 (e z), x ∈ Set.range e → P x := by
  obtain ⟨U,hu,ho,hz⟩ := mem_nhds_iff.mp h
  have hn : e z ∈ (e '' Uᶜ)ᶜ := by
    rintro ⟨a,ha,ha'⟩
    exact ha (he.injective ha' ▸ hz)
  filter_upwards [(he.isClosedMap _ ho.isClosed_compl).isOpen_compl.mem_nhds hn] with x hx
  rintro ⟨a,rfl⟩
  exact hu (Classical.byContradiction fun h' => hx ⟨a,h',rfl⟩)

def AxisAt {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] {D : Set E} (q : D → X) (Z : Set X) : Prop :=
  ∀ i ∈ Z, ∃ C : OrbitChart q i, ∀ y, C.chart y ∈ Z ↔ y.val.2 = 0

variable {m : ℕ} {L R S T : Finset Label} {w : Label → ℚ} {c : ℚ}

theorem side_parameter (m : ℕ) (hw : Decreasing L w) (hg : Generic L w)
    (ht : Tied L w c S T) (he : S ∪ T = R) :
    ∃ θ : Parameter, ∀ A ∈ side m w c R S, θ.Stable A := by
  subst R
  obtain ⟨x,y,hxc,hcy,hx,hy,h₁,h₂⟩ := regular_neighbors L w c
  have hst : S ∪ T ∈ family L := by
    obtain ⟨hs, hne⟩ := mem_family.mp ht.1
    exact mem_family.mpr ⟨Finset.union_subset hs (mem_family.mp ht.2.1).1,
      hne.mono Finset.subset_union_left⟩
  have ha (p : ℚ) (h : locus m w p (S ∪ T) = side m w c (S ∪ T) S) :
      ∃ θ : Parameter, ∀ A ∈ side m w c (S ∪ T) S, θ.Stable A := by
    obtain ⟨θ,hθ⟩ := common_parameter (m := m) hw p (slope w p (S ∪ T))
    rw [← h]
    exact ⟨θ,fun A hA => (hθ _ hst rfl A).mpr hA⟩
  rcases lt_or_gt_of_ne (hg.transverse ht) with h | h
  · have e := (adjacent_loci m hg hx hy hxc hcy h₁ h₂ ht.flip h).1
    rw [Finset.union_comm T S] at e
    exact ha x e
  · exact ha y (adjacent_loci m hg hx hy hxc hcy h₁ h₂ ht h).2

theorem nonsplit_axis (hw : Decreasing L w) (hg : Generic L w)
    (ht : Tied L w c S T) (he : S ∪ T = R)
    [CompactSpace (orbit (locus m w c S) × orbit (locus m w c T))]
    (D : locus m w c S) (E : locus m w c T)
    (hx : IsOpen (side m w c R S)) (hy : IsOpen (side m w c R T))
    (h : nonsplit m w c R T ⊆ side m w c R S) :
    AxisAt (Quotient.mk (orbitRel (side m w c R S))) (Set.range (orbitInclusion h)) := by
  let A := nonsplit m w c R T
  let X := side m w c R S
  let Y := side m w c R T
  let q := Quotient.mk (orbitRel X)
  let Z := Set.range (orbitInclusion h)
  have hd : X \ Y = A := by
    unfold X Y A
    rw [← he]
    exact changed_eq_nonsplit m hw hg ht
  have hc : IsClosedEmbedding (orbitInclusion h) := by
    have hs : Saturated A := hd ▸ saturated_changed m w c R S T
    apply closed_orbitInclusion h hs
    have hp : ((Subtype.val : X → _) ⁻¹' A) = ((Subtype.val : X → _) ⁻¹' Y)ᶜ := by
      rw [← hd]
      ext x
      exact and_iff_right x.property
    exact hp.symm ▸ (hy.preimage continuous_subtypeVal).isClosed_compl
  obtain ⟨θ,hθ⟩ := side_parameter m hw hg ht he
  have hr : R.Nonempty := by
    rw [← he]
    exact (mem_family.mp ht.1).2.mono Finset.subset_union_left
  let H := filteredEquations (θ := θ) hr hx (saturated_side m w c R S) hθ
  rintro _ ⟨z,rfl⟩
  obtain ⟨a,ha,p,hp⟩ := nearby_presentation hw hg ht he D E z
  let a' : X := ⟨a.val,h a.property⟩
  have ha' : q a' = orbitInclusion h z := congrArg (orbitInclusion h) ha
  let B := incidenceSpace p.coords m
  have hl : LinearLocus q a' B Z := by
    refine ⟨(mem_incidence p.coords a.val).mpr p.triangular.invariant,?_,?_⟩
    · intro b hb
      have hu := p.triangular.wall ht he p.labels
      have hmem : b.val ∈ A := by
        rw [← hd]
        exact ⟨b.property,fun h' => h'.2 ⟨p.sub,(mem_incidence p.coords b.val).mp hb,
          hu.2.1,hu.2.2.1,p.labels⟩⟩
      exact ⟨Quotient.mk (orbitRel A) ⟨b.val,hmem⟩,rfl⟩
    · intro O ho
      rw [ha']
      apply near_range hc
      filter_upwards [hp O ho] with y hy'
      obtain ⟨b,hb,hb',rfl⟩ := hy'
      exact ⟨⟨b.val,h b.property⟩,hb,(mem_incidence p.coords _).mpr hb',rfl⟩
  rw [← ha']
  exact H.axis_through hl (p.triangular.incidence_condition hw hg ht p.stableLeft p.stableRight)

end BLMMRPrimitive.Flags
end
