import KroneckerBLMMREulerCompactPatch
import KroneckerBLMMRFlagChartCover

/-!
# Product charts and local lifts from compact enlargements

The inverse of a compact parametrization is continuous on every
open patch it covers. Pulling a local lift through this inverse
gives a local lift on the total space.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Tower

theorem lift_from_patch {Y D A : Type} [TopologicalSpace Y] [TopologicalSpace D]
    [TopologicalSpace A] [T2Space Y] [CompactSpace D]
    (q : A → Y) {P : Set Y} (ho : IsOpen P)
    (g : D → Y) (hg : Continuous g) (hi : Function.Injective g)
    (hs : ∀ y : P, ∃ z, g z = y.val)
    (hl : ∀ z, ∃ O : Set D, IsOpen O ∧ z ∈ O ∧
      ∃ r : O → A, Continuous r ∧ ∀ u, q (r u) = g u.val)
    (y : Y) (hy : y ∈ P) :
    ∃ O : Set Y, IsOpen O ∧ y ∈ O ∧
      ∃ a : O → A, Continuous a ∧ ∀ u, q (a u) = u.val := by
  choose z hz using hs
  have hc : Continuous z := by
    apply continuous_iff_isClosed.mpr
    intro s hsc
    have he : z ⁻¹' s = (Subtype.val : P → Y) ⁻¹' (g '' s) := by
      ext p
      constructor
      · exact fun h => ⟨z p,h,hz p⟩
      · rintro ⟨d,hd,hp⟩
        change z p ∈ s
        rwa [← hi (hp.trans (hz p).symm)]
    rw [he]
    exact (hg.isClosedMap s hsc).preimage continuous_subtypeVal
  let v : P := ⟨y,hy⟩
  obtain ⟨N,hn,hv,r,hr,he⟩ := hl (z v)
  let O := (Subtype.val : P → Y) '' (z ⁻¹' N)
  have hop : IsOpen O := ho.isOpenMap_subtypeVal _ (hn.preimage hc)
  have hsub (u : O) : u.val ∈ P := by
    obtain ⟨p,_,hp⟩ := u.property
    exact hp ▸ p.property
  let j : O → P := fun u => ⟨u.val,hsub u⟩
  have hj : Continuous j := continuous_subtypeVal.subtype_mk _
  have hmem (u : O) : z (j u) ∈ N := by
    obtain ⟨p,hp,heq⟩ := u.property
    rw [show j u = p from Subtype.ext heq.symm]
    exact hp
  let b : O → N := fun u => ⟨z (j u),hmem u⟩
  have hb : Continuous b := (hc.comp hj).subtype_mk _
  exact ⟨O,hop,⟨v,hv,rfl⟩,r ∘ b,hr.comp hb,fun u => (he (b u)).trans (hz (j u))⟩

theorem patch_products {X Y F : TopCat.{0}} {A : Type} [TopologicalSpace A]
    [T2Space Y] [CompactSpace F] (f : Y → X) (q : A → Y)
    (fine : FineCovers X) (hf : Continuous f)
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ K : Set X, IsCompact K → K ⊆ U →
        ∃ g : K × F → Y, Continuous g ∧ Function.Injective g ∧
          (∀ z, f (g z) = z.1.val) ∧ (∀ y, f y ∈ K → ∃ z, g z = y) ∧
          ∀ z, ∃ O : Set (K × F), IsOpen O ∧ z ∈ O ∧
            ∃ r : O → A, Continuous r ∧ ∀ u, q (r u) = g u.val) :
    LocalProduct X Y F ∧ ∀ y : Y, ∃ O : Set Y, IsOpen O ∧ y ∈ O ∧
      ∃ a : O → A, Continuous a ∧ ∀ u, q (a u) = u.val := by
  choose U ho hu charts using h
  obtain ⟨atlas,cover⟩ := fine U ho hu
  constructor
  · apply LocalProduct.of_compact_patches atlas f
    intro i
    obtain ⟨x,K,hk,hc,hs⟩ := cover i
    obtain ⟨g,hg,hi,hp,hcov,_⟩ := charts x K hc hs
    exact ⟨K,hk,hc,g,hg,hi,hp,hcov⟩
  · intro y
    obtain ⟨i,hy⟩ := atlas.cover (f y)
    obtain ⟨x,K,hk,hc,hs⟩ := cover i
    obtain ⟨g,hg,hi,_,hcov,hl⟩ := charts x K hc hs
    let : CompactSpace K := isCompact_iff_compactSpace.mp hc
    exact lift_from_patch q ((atlas.isOpen i).preimage hf) g hg hi
      (fun p => hcov p.val (hk p.property)) hl y hy

end BLMMRPrimitive.Flags.Tower
end
