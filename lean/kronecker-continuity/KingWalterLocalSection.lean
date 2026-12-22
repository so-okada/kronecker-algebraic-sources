import KingWalterProjectedPatch

/-! The global incidence section has a signed linear model in a chart
about its zero on each slice. Both domain charts are open embeddings,
and the fiber coordinates parametrize the full image of the projector. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KroneckerAllMPublishedDatum KroneckerApplicationScope KroneckerOrdinarySingularEuler
open CategoryTheory
open scoped Topology
open Topology

variable {A B E W : Type} [TopologicalSpace A] [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]

def sectionChart (P : B → W →ₗ[ℂ] W) (σ : B → W) (a : A) (f : A → B) (g : A → E)
    (N : E →L[ℝ] E) (τ : A → E →ₗ[ℂ] W) : Prop :=
  IsOpenEmbedding f ∧ IsOpenEmbedding g ∧ g a = 0 ∧
  (∀ v, Continuous fun z => τ z v) ∧ (∀ z, fixedFrame (P (f z)) (τ z)) ∧
  (∀ z, σ (f z) = τ z (N (g z))) ∧ Function.Bijective N ∧
  LinearMap.det (fderiv ℝ N 0).toLinearMap = 1

theorem sectionChart_zero {P : B → W →ₗ[ℂ] W} {σ : B → W} {a : A} {f : A → B}
    {g : A → E} {N : E →L[ℝ] E} {τ : A → E →ₗ[ℂ] W}
    (h : sectionChart P σ a f g N τ) (z : A) : σ (f z) = 0 ↔ z = a := by
  obtain ⟨_,hg,ha,_,ht,he,hn,_⟩ := h
  rw [he]
  constructor
  · intro hz
    apply hg.injective
    rw [ha]
    exact hn.1 (((ht z).1 (hz.trans (map_zero _).symm)).trans (map_zero _).symm)
  · rintro rfl
    rw [ha,map_zero,map_zero]

variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)
  {α : D.V → ℤ} (hα : degree D α = 1)
  (M : Representatives D) (F : ArrowCoords D →L[ℂ] VertexSpace D)
  {Z H K : Type} [TopologicalSpace Z]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
  {q : Y × Y → Z} {R : Z → H →ₗ[ℂ] H} {S : Z → K →ₗ[ℂ] K}
  {j : Y × Y → VertexSpace D →ₗ[ℂ] H} {r : Y × Y → H →ₗ[ℂ] VertexSpace D}
  {k : Y × Y → ArrowCoords D →ₗ[ℂ] K} {s : Y × Y → K →ₗ[ℂ] ArrowCoords D}

variable [FiniteDimensional ℂ H]

theorem incidence_section_chart (hF : IsSplitting D M F)
    (ha : realizesCore q (vertexHomBundle D hz P hα) R j r)
    (hb : realizesCore q (arrowHomBundle D hz P hα) S k s) (hq : Continuous q) :
    let x := P.project M
    let T := ↥(LinearMap.ker (R (q (x,x))))
    ∃ U : Set Y, IsOpen U ∧ ∃ hx : x ∈ U,
      ∃ f : U × OrbitSpace D M × T → Y × Projectivization ℂ H,
      ∃ g : U × OrbitSpace D M × T → ColumnModel D M F T,
      ∃ τ : U × OrbitSpace D M × T → ColumnModel D M F T →ₗ[ℂ] (H →L[ℂ] K × H),
        (∀ z, (f z).1 = z.1.val) ∧
        sectionChart (fun p => lineTwist (sumProjection R S) (q (x,p.1),p.2))
          (fun p => incidenceSection D hz P j r k ((x,p.1),p.2)) (⟨x,hx⟩,0)
          f g (incidenceNormal (SliceSpace D M.val F) (OrbitSpace D M × T)) τ := by
  let x := P.project M
  let T := ↥(LinearMap.ker (R (q (x,x))))
  obtain ⟨O,B,ho,hx,hb',_,_,e,L,hL,hp,he,hn⟩ := normal_chart D hz P M F hF
  obtain ⟨W,hw,hwx,l,hl,hl'⟩ := nullFrame_neighborhood ha.1 (q (x,x))
  let d : Y → Z := fun y => q (x,y)
  have hd : Continuous d := hq.comp (continuous_const.prodMk continuous_id)
  let U := O ∩ sectionDomain D hz P x ∩ d ⁻¹' W
  have hu : IsOpen U := (ho.inter (sectionDomain_spec D hz P x).1).inter (hw.preimage hd)
  have hu0 : x ∈ U := ⟨⟨hx,(sectionDomain_spec D hz P x).2.1⟩,hwx⟩
  let o : O := ⟨x,hx⟩
  let i : U → O := fun y => ⟨y.val,y.property.1.1⟩
  have hi : IsOpenEmbedding i :=
    IsOpenEmbedding.inclusion (show U ⊆ O from fun _ h => h.1.1)
      (hu.preimage continuous_subtypeVal)
  let y : U → SliceSpace D M.val F := fun w => (e (i w)).val
  have hy : IsOpenEmbedding y :=
    hb'.isOpenEmbedding_subtypeVal.comp (e.isOpenEmbedding.comp hi)
  let w : U → W := fun z => ⟨d z.val,z.property.2⟩
  have cw : Continuous w := (hd.comp continuous_subtypeVal).subtype_mk _
  let p : U → Y × Y := fun z => (x,z.val)
  have cp : Continuous p := continuous_const.prodMk continuous_subtypeVal
  have hm : ∀ z, p z ∈ pairDomain D hz P (x,x) :=
    fun z => ⟨(sectionDomain_spec D hz P x).2.1,z.property.1.2⟩
  let G := fun z => straightener D M F (0,(y z).val)
  have cg : Continuous G := (straightener_continuous D M F).comp
    (continuous_const.prodMk (continuous_subtypeVal.comp hy.continuous))
  have h0 : (e o).val = 0 := (he o).mpr rfl
  have hG (z : U) : IsUnit (G z) := by
    have h := (hn o (i z)).1
    rw [h0] at h
    exact h
  have hcol (z : U) (v : OrbitSpace D M) :
      pairedComplex D (repCoords D (L o),repCoords D (L (i z))) (sumSource D M F (1,v)) =
        G z (sumTarget D M F (-y z,v)) := by
    have h := (hn o (i z)).2 1 v
    rw [h0,zero_sub,one_smul] at h
    exact h
  obtain ⟨ψ,hψ,τ,ht,hf,hσ⟩ := projected_patch D hz P hα M F hF ha hb p cp (x,x) hm
    (fun _ => L o) (fun z => L (i z)) continuous_const (hL.comp hi.continuous)
    (fun _ => hp o) (fun z => hp (i z)) (fun z => l (w z)) (fun z => hl' (w z))
    (fun t => (hl t).comp cw) G cg hG y hcol
  let f := fun z : U × OrbitSpace D M × T => (z.1.val,ψ z)
  let g := fun z : U × OrbitSpace D M × T => (y z.1,z.2)
  have of' : IsOpenEmbedding f :=
    (hu.isOpenEmbedding_subtypeVal.prodMap
      (Homeomorph.refl (Projectivization ℂ H)).isOpenEmbedding).comp hψ
  have og : IsOpenEmbedding g :=
    hy.prodMap (Homeomorph.refl (OrbitSpace D M × T)).isOpenEmbedding
  exact ⟨U,hu,hu0,f,g,τ,fun _ => rfl,of',og,Prod.ext h0 rfl,ht,hf,hσ,
    (incidenceNormal_involutive _ _).bijective,(incidenceNormal_regular _ _ 0).2⟩

end KingWalterExperiment
