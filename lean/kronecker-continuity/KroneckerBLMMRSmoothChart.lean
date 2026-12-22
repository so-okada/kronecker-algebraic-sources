import KroneckerBLMMRSmoothOrbit
import KroneckerBLMMREulerCoordinates

/-!
# Analytic charts on an open quotient

A coordinate on the quotient has an analytic representative in the
ambient vector space and an analytic inverse on an open set of
representatives. This description avoids a smoothness assumption on
the quotient map.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace BLMMRPrimitive.Flags
open Topology Filter
open scoped ContDiff

variable {E V X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace X]
    {D : Set E} {q : D → X}

structure OrbitChart {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] {D : Set E} (q : D → X) (i : X) where
  r : ℕ
  n : ℕ
  domain : Set (Model r n)
  opened : IsOpen domain
  lift : Model r n → E
  smooth : ContDiff ℂ ω lift
  patch : Set E
  isOpen_patch : IsOpen patch
  sub : patch ⊆ D
  into : ∀ y ∈ domain, lift y ∈ patch
  read : E → Model r n
  analytic : ∀ z ∈ patch, ContDiffAt ℂ ω read z
  detects : ∀ z : D, z.val ∈ patch → ∀ y : domain,
    q z = q ⟨lift y.val,sub (into y.val y.property)⟩ ↔ read z.val = y.val
  through : ∃ y : domain, q ⟨lift y.val,sub (into y.val y.property)⟩ = i

namespace OrbitChart

variable {i j : X} (P : OrbitChart q i)

def representative (y : P.domain) : D := ⟨P.lift y.val,P.sub (P.into y.val y.property)⟩

def chart (y : P.domain) : X := q (P.representative y)

theorem read_lift (y : P.domain) : P.read (P.lift y.val) = y.val :=
  (P.detects (P.representative y) (P.into _ y.property) y).mp rfl

theorem embedding (H : OrbitEquations V q) : IsOpenEmbedding P.chart := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · have h : Continuous P.representative :=
      (P.smooth.continuous.comp continuous_subtypeVal).subtype_mk _
    exact H.projection.continuous.comp h
  · intro y z h
    exact Subtype.ext ((P.read_lift y).symm.trans
      ((P.detects (P.representative y) (P.into _ y.property) z).mp h))
  · intro U hu
    let B := Subtype.val '' U
    have hb : IsOpen B := P.opened.isOpenMap_subtypeVal U hu
    have hc : ContinuousOn P.read P.patch :=
      fun z hz => (P.analytic z hz).continuousAt.continuousWithinAt
    have he : P.chart '' U = q '' ((Subtype.val : D → E) ⁻¹' (P.patch ∩ P.read ⁻¹' B)) := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨P.representative y,⟨P.into _ y.property,y,hy,(P.read_lift y).symm⟩,rfl⟩
      · rintro ⟨z,⟨hz,y,hy,he⟩,rfl⟩
        exact ⟨y,hy,((P.detects z hz y).mpr he.symm).symm⟩
    rw [he]
    exact H.projection.isOpenMap _ ((hc.isOpen_inter_preimage P.isOpen_patch hb).preimage
      continuous_subtypeVal)

theorem transition (H : OrbitEquations V q) (Q : OrbitChart q j)
    (y : P.domain) (z : Q.domain) (he : P.chart y = Q.chart z) :
    ∃ f : Model P.r P.n → Model Q.r Q.n, ContDiffAt ℂ ω f y.val ∧ f y.val = z.val ∧
      ∀ᶠ v in 𝓝 y.val, ∃ hv : v ∈ P.domain, ∃ hw : f v ∈ Q.domain,
        P.chart ⟨v,hv⟩ = Q.chart ⟨f v,hw⟩ := by
  obtain ⟨g,hg,hm⟩ := H.move (P.representative y) (Q.representative z) he
  change g (P.lift y.val) = Q.lift z.val at hg
  let k := g ∘ P.lift
  have hk : ContDiff ℂ ω k := g.contDiff.comp P.smooth
  have hq : k y.val ∈ Q.patch := by
    change g (P.lift y.val) ∈ Q.patch
    rw [hg]
    exact Q.into _ z.property
  let f := Q.read ∘ k
  have hf : ContDiffAt ℂ ω f y.val := (Q.analytic _ hq).comp _ hk.contDiffAt
  have h0 : f y.val = z.val := (congrArg Q.read hg).trans (Q.read_lift z)
  refine ⟨f,hf,h0,?_⟩
  have ht : f y.val ∈ Q.domain := h0.symm ▸ z.property
  filter_upwards [P.opened.mem_nhds y.property, hk.continuous.continuousAt
    (Q.isOpen_patch.mem_nhds hq), hf.continuousAt (Q.opened.mem_nhds ht)] with v hv hw hu
  obtain ⟨hd,h⟩ := hm (P.representative ⟨v,hv⟩)
  exact ⟨hv,hu,h.symm.trans ((Q.detects ⟨k v,hd⟩ hw ⟨f v,hu⟩).mpr rfl)⟩

end OrbitChart

end BLMMRPrimitive.Flags
end
