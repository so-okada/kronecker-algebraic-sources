import KroneckerBLMMRSmoothAdapted
import KroneckerBLMMRFlagStarCompact

/-!
# Convex submanifold charts at a wall

At each orbit belonging to just one chamber the changed part is a
coordinate subspace in arbitrarily small convex analytic charts.
The statement allows either orientation of the tied pair. Both
compactness of the factors and their nonemptiness at a changed
orbit follow from the wall data.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace BLMMRPrimitive.Flags
open Topology Metric

theorem AxisAt.convex_basis {E V X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace X]
    {D : Set E} {q : D → X} {Z : Set X} (h : AxisAt q Z) (H : OrbitEquations V q)
    (i : X) (hi : i ∈ Z) (O : Set X) (ho : IsOpen O) (hx : i ∈ O) :
    ∃ C : OrbitChart q i, IsOpenEmbedding C.chart ∧ Convex ℝ C.domain ∧
      Set.range C.chart ⊆ O ∧ ∀ p, C.chart p ∈ Z ↔ p.val.2 = 0 := by
  obtain ⟨P,hP⟩ := h i hi
  obtain ⟨u,hu⟩ := P.through
  change P.chart u = i at hu
  let W := (Subtype.val : P.domain → _) '' (P.chart ⁻¹' O)
  have hw : IsOpen W := P.opened.isOpenMap_subtypeVal _ (ho.preimage (P.embedding H).continuous)
  have hm : u.val ∈ W := ⟨u,show P.chart u ∈ O by rw [hu]; exact hx,rfl⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds hm)
  let U := ball u.val r
  have hsub : U ⊆ P.domain := by
    intro y hy
    obtain ⟨p,_,rfl⟩ := hs hy
    exact p.property
  let C : OrbitChart q i :=
    ⟨P.r,P.n,U,isOpen_ball,P.lift,P.smooth,P.patch,P.isOpen_patch,P.sub,
      fun y h => P.into y (hsub h),P.read,P.analytic,
      fun z h y => P.detects z h ⟨y.val,hsub y.property⟩,⟨⟨u.val,mem_ball_self hr⟩,hu⟩⟩
  refine ⟨C,C.embedding H,convex_ball _ _,?_,fun p => hP ⟨p.val,hsub p.property⟩⟩
  rintro _ ⟨⟨y,hy⟩,rfl⟩
  obtain ⟨p,hp,rfl⟩ := hs hy
  exact hp

variable {m : ℕ} {L R S T : Finset Label} {w : Label → ℚ} {c : ℚ}

def changedPart (X Y : Set (Blocks m R R)) : Set (orbit X) :=
  Set.range (orbitInclusion ((fun _ h => h.1) : X \ Y ⊆ X))

theorem side_axis (m : ℕ) (hw : Decreasing L w) (hg : Generic L w)
    (ht : Tied L w c S T) (he : S ∪ T = R) :
    let X := side m w c R S
    let Y := side m w c R T
    let q := Quotient.mk (orbitRel X)
    ∃ _H : OrbitEquations (Changes R R) q, AxisAt q (changedPart X Y) ∧
      IsOpen Y ∧ CompactSpace (orbit X) := by
  let X := side m w c R S
  let Y := side m w c R T
  have hdata : IsOpen X ∧ IsOpen Y ∧ CompactSpace (orbit X) ∧
      CompactSpace (orbit (locus m w c S)) ∧ CompactSpace (orbit (locus m w c T)) := by
    unfold X Y
    rw [← he]
    rcases lt_or_gt_of_ne (hg.transverse ht) with hr | hr
    · obtain ⟨ht',hs',_,hx'⟩ := wall_compact m hw hg ht.flip hr
      obtain ⟨hy,hx⟩ := open_sides m hw hg ht.flip hr
      rw [Finset.union_comm S T]
      exact ⟨hx,hy,hx',hs',ht'⟩
    · obtain ⟨hs',ht',hx',_⟩ := wall_compact m hw hg ht hr
      obtain ⟨hx,hy⟩ := open_sides m hw hg ht hr
      exact ⟨hx,hy,hx',hs',ht'⟩
  obtain ⟨hx,hy,cx,cs,ct⟩ := hdata
  let := cs
  let := ct
  obtain ⟨θ,hθ⟩ := side_parameter m hw hg ht he
  have hr : R.Nonempty := by
    rw [← he]
    exact (mem_family.mp ht.1).2.mono Finset.subset_union_left
  refine ⟨filteredEquations (θ := θ) hr hx (saturated_side m w c R S) hθ,?_,hy,cx⟩
  have hz : ∀ A : Set (Blocks m R R), A = nonsplit m w c R T → ∀ h : A ⊆ X,
      AxisAt (Quotient.mk (orbitRel X)) (Set.range (orbitInclusion h)) := by
    intro A hA
    subst A
    intro h i hi
    obtain ⟨z,hz⟩ := hi
    obtain ⟨a,rfl⟩ := Quotient.mk_surjective z
    obtain ⟨p⟩ := (nonsplit_iff_presentation ht he).mp a.property
    exact nonsplit_axis hw hg ht he ⟨p.left,p.stableLeft⟩ ⟨p.right,p.stableRight⟩
      hx hy h i ⟨_,hz⟩
  have hd : X \ Y = nonsplit m w c R T := by
    unfold X Y
    rw [← he]
    exact changed_eq_nonsplit m hw hg ht
  exact hz _ hd (fun _ h => h.1)

theorem changed_submanifold (m : ℕ) (hw : Decreasing L w) (hg : Generic L w)
    (ht : Tied L w c S T) (he : S ∪ T = R) :
    let X := side m w c R S
    let Y := side m w c R T
    let Z := changedPart X Y
    IsClosed Z ∧ ∀ i ∈ Z, ∀ O : Set (orbit X), IsOpen O → i ∈ O →
      ∃ C : OrbitChart (Quotient.mk (orbitRel X)) i, IsOpenEmbedding C.chart ∧
        Convex ℝ C.domain ∧ Set.range C.chart ⊆ O ∧
        ∀ p, C.chart p ∈ Z ↔ p.val.2 = 0 := by
  obtain ⟨H,h,hy,_⟩ := side_axis m hw hg ht he
  obtain ⟨_,ha,_⟩ := wall_orbit_pieces (saturated_side m w c R S)
    (saturated_side m w c R T) (hy.preimage continuous_subtypeVal)
  exact ⟨ha.isClosed_range,h.convex_basis H⟩

end BLMMRPrimitive.Flags
end
