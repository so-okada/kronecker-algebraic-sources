import Mathlib

/-!
# Open and closed inclusions of quotient spaces

When the included set contains every fibre it meets, pulling back an
image in the lower row of the quotient square gives the corresponding
image in the upper row. This transfers openness and closedness.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

private theorem pullback_image {A B X Y : Type}
    {i : A → B} {f : X → Y} {p : A → X} {q : B → Y}
    (hinj : Function.Injective f) (hcomm : q ∘ i = f ∘ p)
    (hrange : Set.range i = q ⁻¹' Set.range f) (S : Set X) :
    q ⁻¹' (f '' S) = i '' (p ⁻¹' S) := by
  ext b
  constructor
  · rintro ⟨x, hx, he⟩
    have hb : b ∈ Set.range i := by
      rw [hrange]
      exact ⟨x, he⟩
    obtain ⟨a, rfl⟩ := hb
    have hxa : x = p a := hinj (he.trans (congrFun hcomm a))
    have ha : p a ∈ S := by rw [← hxa]; exact hx
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨p a, ha, (congrFun hcomm a).symm⟩

variable {A B X Y : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y]

theorem quotient_open_inclusion (i : A → B) (f : X → Y) (p : A → X) (q : B → Y)
    (hp : Topology.IsQuotientMap p) (hq : Topology.IsQuotientMap q)
    (hf : Continuous f) (hinj : Function.Injective f) (hcomm : q ∘ i = f ∘ p)
    (hrange : Set.range i = q ⁻¹' Set.range f) (hi : Topology.IsOpenEmbedding i) :
    Topology.IsOpenEmbedding f := by
  refine .of_continuous_injective_isOpenMap hf hinj ?_
  intro S hS
  apply hq.isCoinducing.isOpen_preimage.mp
  rw [pullback_image hinj hcomm hrange S]
  exact hi.isOpenMap _ (hp.isCoinducing.isOpen_preimage.mpr hS)

theorem quotient_closed_inclusion (i : A → B) (f : X → Y) (p : A → X) (q : B → Y)
    (hp : Topology.IsQuotientMap p) (hq : Topology.IsQuotientMap q)
    (hf : Continuous f) (hinj : Function.Injective f) (hcomm : q ∘ i = f ∘ p)
    (hrange : Set.range i = q ⁻¹' Set.range f) (hi : Topology.IsClosedEmbedding i) :
    Topology.IsClosedEmbedding f := by
  refine .of_continuous_injective_isClosedMap hf hinj ?_
  intro S hS
  apply hq.isCoinducing.isClosed_preimage.mp
  rw [pullback_image hinj hcomm hrange S]
  exact hi.isClosedMap _ (hp.isCoinducing.isClosed_preimage.mpr hS)

end BLMMRPrimitive.Flags
