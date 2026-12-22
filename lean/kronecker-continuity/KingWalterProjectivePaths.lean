import KingWalterProjectivePatches
import TauCeti.AlgebraicTopology.FundamentalGroupoid.CoverGeneration

/-! A common base point and path-connected overlaps make the path
classes from the base point independent of the affine chart. Cover
generation then controls every path, including those crossing charts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace KingWalterExperiment
open CategoryTheory Set Topology
open scoped unitInterval

theorem simplyConnected_of_based_cover {X ι : Type} [TopologicalSpace X]
    (p : X) (U : ι → Set X) (hU : ∀ x, ∃ i, U i ∈ 𝓝 x)
    (hp : ∀ i, p ∈ U i) (hs : ∀ i, IsSimplyConnected (U i))
    (hi : ∀ i j, IsPathConnected (U i ∩ U j)) :
    SimplyConnectedSpace X := by
  choose k hk using hU
  have hx (x : X) : x ∈ U (k x) := mem_of_mem_nhds (hk x)
  let b (x : X) := (hs (k x)).isPathConnected.joinedIn p (hp _) x (hx x)
  let a (x : X) : FundamentalGroupoid.mk p ⟶ FundamentalGroupoid.mk x :=
    Path.Homotopic.Quotient.mk (b x).somePath
  have hc (i : ι) (x : X) (h : x ∈ U i) (γ : Path p x) (hγ : ∀ t, γ t ∈ U i) :
      a x = Path.Homotopic.Quotient.mk γ := by
    let d := (hi (k x) i).joinedIn p ⟨hp _,hp _⟩ x ⟨hx x,h⟩
    obtain ⟨K,-⟩ := Path.exists_homotopy_forall_mem_of_isSimplyConnected (hs (k x))
      (p := (b x).somePath) (q := d.somePath) (b x).somePath_mem
        (fun t => (d.somePath_mem t).1)
    obtain ⟨L,-⟩ := Path.exists_homotopy_forall_mem_of_isSimplyConnected (hs i)
      (p := d.somePath) (q := γ) (fun t => (d.somePath_mem t).2) hγ
    exact (Path.Homotopic.Quotient.eq.mpr ⟨K⟩).trans
      (Path.Homotopic.Quotient.eq.mpr ⟨L⟩)
  let S : Subgroupoid (FundamentalGroupoid X) :=
    { arrows x y := {f | a x.as ≫ f = a y.as}
      inv := fun {x y f} hf => by
        change a x.as ≫ f = a y.as at hf
        change a y.as ≫ Groupoid.inv f = a x.as
        rw [← hf,Category.assoc,Groupoid.comp_inv,Category.comp_id]
      mul := fun {x y z f} hf {g} hg => by
        change a x.as ≫ f = a y.as at hf
        change a y.as ≫ g = a z.as at hg
        change a x.as ≫ f ≫ g = a z.as
        rw [← Category.assoc,hf,hg] }
  have hcover : ∀ x, ∃ i, U i ∈ 𝓝 x := fun x => ⟨k x,hk x⟩
  have hS : S = ⊤ := by
    rw [eq_top_iff, ← TauCeti.FundamentalGroupoid.iSup_im_map_subtypeVal_eq_top hcover]
    refine iSup_le fun i => ?_
    rw [Subgroupoid.im, Subgroupoid.map_le_iff_le_comap]
    rintro ⟨⟨x⟩,⟨y⟩,g⟩ -
    induction g using Path.Homotopic.Quotient.ind with
    | mk δ =>
      let c := (hs i).isPathConnected.joinedIn p (hp i) x.val x.property
      let γ : Path x.val y.val := δ.map continuous_subtypeVal
      have hm : ∀ t, (c.somePath.trans γ) t ∈ U i := by
        apply range_subset_iff.mp
        rw [Path.trans_range]
        exact union_subset (range_subset_iff.mpr c.somePath_mem)
          (range_subset_iff.mpr (fun t => (δ t).property))
      change a x.val ≫ (Path.Homotopic.Quotient.mk γ :
        FundamentalGroupoid.mk x.val ⟶ FundamentalGroupoid.mk y.val) = a y.val
      exact (congrArg (fun f : FundamentalGroupoid.mk p ⟶ FundamentalGroupoid.mk x.val =>
          f ≫ (Path.Homotopic.Quotient.mk γ :
            FundamentalGroupoid.mk x.val ⟶ FundamentalGroupoid.mk y.val))
        (hc i x.val x.property c.somePath c.somePath_mem)).trans
          (hc i y.val y.property (c.somePath.trans γ) hm).symm
  have ha {x y : FundamentalGroupoid X} (f : x ⟶ y) : a x.as ≫ f = a y.as := by
    have h : f ∈ S.arrows x y := by rw [hS]; trivial
    exact h
  refine simply_connected_iff_paths_homotopic.mpr ⟨⟨⟨p⟩,?_⟩,?_⟩
  · exact fun x y => ⟨(b x).somePath.symm.trans (b y).somePath⟩
  · intro x y
    refine ⟨fun f g => ?_⟩
    exact (cancel_epi (a x)).mp
      ((ha (x := .mk x) (y := .mk y) f).trans (ha (x := .mk x) (y := .mk y) g).symm)

theorem projective_simplyConnected {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [FiniteDimensional ℂ H] (p : Projectivization ℂ H) :
    SimplyConnectedSpace (Projectivization ℂ H) := by
  let J := {f : Module.Dual ℂ H // f p.rep = 1}
  let U : J → Set (Projectivization ℂ H) := fun f => dualPatch f.val
  have hp (f : J) : p ∈ U f := by
    change f.val p.rep ≠ 0
    rw [f.property]
    exact one_ne_zero
  refine simplyConnected_of_based_cover p U ?_ hp ?_ ?_
  · intro x
    obtain ⟨f,hp',hx⟩ := dualPatch_through p x
    exact ⟨⟨f,hp'⟩,(dualPatch_chart p.rep f hp').1.mem_nhds hx⟩
  · exact fun f => (dualPatch_chart p.rep f.val f.property).2
  · intro f g
    exact ⟨p,⟨hp f,hp g⟩,fun {x} hx =>
      dualPatch_inter_joined f.val g.val p x ⟨hp f,hp g⟩ hx⟩

end KingWalterExperiment
