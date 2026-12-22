import KroneckerBLMMRSmoothDisk
import KroneckerBLMMRSmoothNormal
import KroneckerBLMMRFlagPairCoordinates

/-!
# Finite simultaneous convexity for analytic orbit charts

Choose the centre chart and a neighbourhood in each chart on the
finite list. A small ball of the centre chart inside their intersection
works for every member of the list.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace BLMMRPrimitive.Flags
open Topology Set

variable {E V X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace X]
    {D : Set E} {q : D → X} (H : OrbitEquations V q)

def OrbitEquations.coordinates (P : ∀ i : X, OrbitChart q i) : Coordinates X where
  r i := (P i).r
  n i := (P i).n
  domain i := (P i).domain
  opened i := (P i).opened
  chart i := (P i).chart
  embedding i := (P i).embedding H
  centre i := (P i).through

theorem OrbitEquations.simultaneous (P : ∀ i : X, OrbitChart q i) :
    (H.coordinates P).Small := by
  intro x I hi O ho hx
  obtain ⟨z,hz⟩ := (P x).through
  change (P x).chart z = x at hz
  have local_conv (j : I) :
      ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ r, (P x).disk z r ⊆ W →
        (H.coordinates P).InChart j.val ((P x).disk z r) := by
    obtain ⟨W,hw,hm,h⟩ := (P j.val).convex_disk (P x) H z
      (show (P x).chart z ∈ range (P j.val).chart by rw [hz]; exact hi j.val j.property)
    exact ⟨W,hw,hz ▸ hm,h⟩
  choose W hop hm hp using local_conv
  have hw : IsOpen (O ∩ ⋂ j : I, W j) := ho.inter (isOpen_iInter_of_finite hop)
  have hmem : (P x).chart z ∈ O ∩ ⋂ j : I, W j := by
    rw [hz]
    exact ⟨hx,mem_iInter.mpr hm⟩
  obtain ⟨r,hr,hm',hs⟩ := (P x).disk_small H z _ hw hmem
  rw [hz] at hm'
  exact ⟨(P x).disk z r,hr,hm',fun _ h => (hs h).1,
    fun i h => hp ⟨i,h⟩ r (fun _ hu => mem_iInter.mp (hs hu).2 ⟨i,h⟩)⟩

variable [FiniteDimensional ℂ E]

include H in
theorem OrbitEquations.chart_exists (x : X) : Nonempty (OrbitChart q x) := by
  obtain ⟨a,rfl⟩ := H.projection.surjective x
  obtain ⟨F,hF⟩ := H.splitting a
  obtain ⟨P⟩ := H.projection_exists a F hF
  obtain ⟨_,_,e,_⟩ := axis_basis (⊤ : Submodule ℂ (H.sliceSpace a F))
  obtain ⟨C,_⟩ := P.coordinates e
  exact ⟨C⟩

include H in
theorem OrbitEquations.small : SmallCoordinates X := by
  let P := fun i => Classical.choice (H.chart_exists i)
  exact ⟨H.coordinates P,H.simultaneous P⟩

end BLMMRPrimitive.Flags
end
