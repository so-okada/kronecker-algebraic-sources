import KingWalterMixedModel

/-! A split injection into a fixed vector space over the extended base,
with a continuous idempotent giving the complementary summand. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace KingWalterExperiment

section
open scoped Topology

variable {X V ι : Type} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : VectorBundleCore ℂ X V ι) {n : ℕ} (c : Fin n → ι) (f : Fin n → C(X,ℝ))

def coreCover : Prop :=
  (∀ j, tsupport (f j) ⊆ A.baseSet (c j)) ∧ ∀ x, ∃ j, f j x ≠ 0

theorem coreCover_exists [CompactSpace X] [T2Space X] :
    ∃ n : ℕ, ∃ c : Fin n → ι, ∃ f : Fin n → C(X,ℝ), coreCover A c f := by
  classical
  have ex (x : X) : ∃ g : C(X,ℝ), tsupport g ⊆ A.baseSet (A.indexAt x) ∧ g x ≠ 0 := by
    obtain ⟨g,hg,_,hs,_⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (isCompact_singleton (x := x)) (A.isOpen_baseSet (A.indexAt x))
      (Set.singleton_subset_iff.mpr (A.mem_baseSet_at x))
    exact ⟨g,hs,by rw [show g x = 1 from hg (Set.mem_singleton x)]; exact one_ne_zero⟩
  choose g hg hp using ex
  let U (x : X) := {y | g x y ≠ 0}
  have hU (x : X) : IsOpen (U x) := isOpen_ne_fun (g x).continuous continuous_const
  have hu : Set.univ ⊆ ⋃ x, U x := fun x _ => Set.mem_iUnion.mpr ⟨x,hp x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hU hu
  let e := (Fintype.equivFin s).symm
  refine ⟨_,fun j => A.indexAt (e j).val,fun j => g (e j).val,fun j => hg _,fun x => ?_⟩
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨hys,hxy⟩ := Set.mem_iUnion.mp hy
  obtain ⟨j,hj⟩ := e.surjective ⟨y,hys⟩
  exact ⟨j,by change g (e j).val x ≠ 0; rw [hj]; exact hxy⟩

def coreMass (x : X) : ℂ := ∑ j, (f j x : ℂ) ^ 2

variable (hf : coreCover A c f)

include hf in
theorem coreMass_ne (x : X) : coreMass f x ≠ 0 := by
  obtain ⟨j,hj⟩ := hf.2 x
  have hp : 0 < ∑ k, (f k x) ^ 2 :=
    Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero hj⟩
  unfold coreMass
  exact_mod_cast hp.ne'

def coreInto (i : ι) (x : X) : V →ₗ[ℂ] (Fin n → V) :=
  LinearMap.pi fun j => (f j x : ℂ) • (A.coordChange i (c j) x).toLinearMap

def coreBack (i : ι) (x : X) : (Fin n → V) →ₗ[ℂ] V where
  toFun w := (coreMass f x)⁻¹ • ∑ j, (f j x : ℂ) • A.coordChange (c j) i x (w j)
  map_add' w z := by simp only [Pi.add_apply,map_add,smul_add,Finset.sum_add_distrib]
  map_smul' a w := by
    change (coreMass f x)⁻¹ • (∑ j, (f j x : ℂ) • A.coordChange (c j) i x (a • w j)) =
      a • ((coreMass f x)⁻¹ • ∑ j, (f j x : ℂ) • A.coordChange (c j) i x (w j))
    simp only [map_smul]
    rw [smul_comm a]
    apply congrArg
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun _ _ => smul_comm _ _ _)

include hf in
theorem coreBack_into (i : ι) (x : X) (hi : x ∈ A.baseSet i) (v : V) :
    coreBack A c f i x (coreInto A c f i x v) = v := by
  have h (j : Fin n) : (f j x : ℂ) • A.coordChange (c j) i x
      (coreInto A c f i x v j) = (f j x : ℂ)^2 • v := by
    change (f j x : ℂ) • A.coordChange (c j) i x
      ((f j x : ℂ) • A.coordChange i (c j) x v) = _
    by_cases hj : f j x = 0
    · simp [hj]
    have hx := hf.1 j (subset_closure hj)
    rw [map_smul,A.coordChange_comp i (c j) i x ⟨⟨hi,hx⟩,hi⟩,
      A.coordChange_self i x hi,smul_smul,pow_two]
  change (coreMass f x)⁻¹ • (∑ j, (f j x : ℂ) • A.coordChange (c j) i x
    (coreInto A c f i x v j)) = v
  rw [Finset.sum_congr rfl (fun j _ => h j), ← Finset.sum_smul]
  exact inv_smul_smul₀ (coreMass_ne A c f hf x) v

include hf in
theorem coreInto_change (i k : ι) (x : X) (hi : x ∈ A.baseSet i) (hk : x ∈ A.baseSet k)
    (v : V) :
    coreInto A c f k x (A.coordChange i k x v) = coreInto A c f i x v := by
  funext j
  change (f j x : ℂ) • A.coordChange k (c j) x (A.coordChange i k x v) =
    (f j x : ℂ) • A.coordChange i (c j) x v
  by_cases hj : f j x = 0
  · simp [hj]
  rw [A.coordChange_comp i k (c j) x ⟨⟨hi,hk⟩,hf.1 j (subset_closure hj)⟩ v]

include hf in
theorem coreBack_change (i k : ι) (x : X) (hi : x ∈ A.baseSet i) (hk : x ∈ A.baseSet k)
    (w : Fin n → V) :
    A.coordChange i k x (coreBack A c f i x w) = coreBack A c f k x w := by
  change A.coordChange i k x ((coreMass f x)⁻¹ • ∑ j, (f j x : ℂ) •
    A.coordChange (c j) i x (w j)) = (coreMass f x)⁻¹ • ∑ j, (f j x : ℂ) •
    A.coordChange (c j) k x (w j)
  rw [map_smul,map_sum]
  apply congrArg
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : f j x = 0
  · simp [hj]
  rw [map_smul,A.coordChange_comp (c j) i k x ⟨⟨hf.1 j (subset_closure hj),hi⟩,hk⟩]

end

section
open scoped Topology

variable {X V ι : Type} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : VectorBundleCore ℂ X V ι) {n : ℕ} (c : Fin n → ι) (f : Fin n → C(X,ℝ))

def coreProjection (x : X) : (Fin n → V) →ₗ[ℂ] (Fin n → V) :=
  (coreInto A c f (A.indexAt x) x).comp (coreBack A c f (A.indexAt x) x)

variable (hf : coreCover A c f)

include hf in
theorem coreProjection_chart (i : ι) (x : X) (hi : x ∈ A.baseSet i) (w : Fin n → V) :
    coreProjection A c f x w = coreInto A c f i x (coreBack A c f i x w) := by
  have hx := A.mem_baseSet_at x
  rw [← coreInto_change A c f hf i (A.indexAt x) x hi hx,
    coreBack_change A c f hf i (A.indexAt x) x hi hx]
  rfl

include hf in
theorem coreProjection_idempotent (x : X) (w : Fin n → V) :
    coreProjection A c f x (coreProjection A c f x w) = coreProjection A c f x w := by
  simp only [coreProjection, LinearMap.comp_apply, coreBack_into A c f hf _ x (A.mem_baseSet_at x)]

theorem weighted_change_continuousAt {Z : Type} [TopologicalSpace Z] (g : C(X,ℝ))
    (i k : ι) (p : Z → X) (v : Z → V) (z : Z) (hp : ContinuousAt p z)
    (hv : ContinuousAt v z) (hs : p z ∈ tsupport g → p z ∈ A.baseSet i ∩ A.baseSet k) :
    ContinuousAt (fun y => (g (p y) : ℂ) • A.coordChange i k (p y) (v y)) z := by
  by_cases h : p z ∈ tsupport g
  · have ho := (A.isOpen_baseSet i).inter (A.isOpen_baseSet k)
    have ha := (A.continuousOn_coordChange i k).continuousAt (ho.mem_nhds (hs h))
    exact ((Complex.continuous_ofReal.comp g.continuous).continuousAt.comp hp).smul
      ((ha.comp hp).clm_apply hv)
  · have he : (g : X → ℝ) =ᶠ[𝓝 (p z)] 0 := notMem_tsupport_iff_eventuallyEq.mp h
    apply (continuousAt_const (y := (0 : V))).congr
    filter_upwards [hp.eventually he] with y hy
    change g (p y) = 0 at hy
    simp [hy]

include hf in
theorem coreBack_continuousAt (i : ι) (p : X × (Fin n → V)) (hi : p.1 ∈ A.baseSet i) :
    ContinuousAt (fun q : X × (Fin n → V) => coreBack A c f i q.1 q.2) p := by
  have hm : Continuous (coreMass f) := by
    unfold coreMass
    exact continuous_finsetSum _ fun j _ => (Complex.continuous_ofReal.comp (f j).continuous).pow 2
  let g := fun j : Fin n => fun q : X × (Fin n → V) =>
    (f j q.1 : ℂ) • A.coordChange (c j) i q.1 (q.2 j)
  have hg (j : Fin n) : ContinuousAt (g j) p :=
    weighted_change_continuousAt A (f j) (c j) i Prod.fst (fun q : X × (Fin n → V) => q.2 j) p
      continuousAt_fst ((continuous_apply j).comp continuous_snd).continuousAt
      (fun hj => ⟨hf.1 j hj,hi⟩)
  have hs : ContinuousAt (fun q => ∑ j, g j q) p :=
    tendsto_finsetSum _ fun j _ => hg j
  have h : ContinuousAt (fun q : X × (Fin n → V) => coreMass f q.1) p :=
    (hm.comp continuous_fst).continuousAt
  exact (h.inv₀ (coreMass_ne A c f hf p.1)).smul hs

include hf in
theorem coreProjection_continuous :
    Continuous fun q : X × (Fin n → V) => coreProjection A c f q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  let i := A.indexAt p.1
  have hi : p.1 ∈ A.baseSet i := A.mem_baseSet_at p.1
  let v := fun q : X × (Fin n → V) => coreBack A c f i q.1 q.2
  have hv : ContinuousAt v p := coreBack_continuousAt A c f hf i p hi
  have hc : ContinuousAt (fun q => coreInto A c f i q.1 (v q)) p := by
    rw [continuousAt_pi]
    intro j
    exact weighted_change_continuousAt A (f j) i (c j) Prod.fst v p continuousAt_fst hv
      (fun hj => ⟨hi,hf.1 j hj⟩)
  apply hc.congr
  have hn : ∀ᶠ q in 𝓝 p, q.1 ∈ A.baseSet i :=
    continuousAt_fst.preimage_mem_nhds ((A.isOpen_baseSet i).mem_nhds hi)
  filter_upwards [hn] with q hq
  exact (coreProjection_chart A c f hf i q.1 hq q.2).symm

end

section
open KroneckerScopedModuli KroneckerAllMPublishedDatum

variable {X V ι : Type} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : VectorBundleCore ℂ X V ι) {n : ℕ} (c : Fin n → ι) (f : Fin n → C(X,ℝ))
  (hf : coreCover A c f)

def splitCoordinates {H W : Type} [AddCommGroup H] [Module ℂ H] [AddCommGroup W] [Module ℂ W]
    (j : W →ₗ[ℂ] H) (r : H →ₗ[ℂ] W) (hr : ∀ v, r (j v) = v) :
    H ≃ₗ[ℂ] W × LinearMap.ker (j.comp r) where
  toFun w := (r w, ⟨w - j (r w), by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, map_sub, hr, sub_self, map_zero]⟩)
  invFun q := j q.1 + q.2.val
  left_inv w := by
    change j (r w) + (w - j (r w)) = w
    rw [add_comm,sub_add_cancel]
  right_inv q := by
    have he : r q.2.val = 0 := by
      have h : j (r q.2.val) = 0 := q.2.property
      exact (hr _).symm.trans ((congrArg r h).trans (map_zero r))
    apply Prod.ext
    · change r (j q.1 + q.2.val) = q.1
      rw [map_add, hr, he, add_zero]
    · apply Subtype.ext
      change j q.1 + q.2.val - j (r (j q.1 + q.2.val)) = q.2.val
      rw [map_add,hr,he,add_zero,add_comm (j q.1) q.2.val,add_sub_cancel_right]
  map_add' a b := by
    refine Prod.ext (map_add r a b) (Subtype.ext ?_)
    change a + b - j (r (a + b)) = a - j (r a) + (b - j (r b))
    rw [map_add,map_add]
    abel
  map_smul' a b := by
    refine Prod.ext (map_smul r a b) (Subtype.ext ?_)
    change a • b - j (r (a • b)) = a • (b - j (r b))
    rw [map_smul,map_smul,smul_sub]

def coreCoordinates (x : X) :
    (Fin n → V) ≃ₗ[ℂ] V × LinearMap.ker (coreProjection A c f x) :=
  splitCoordinates (coreInto A c f (A.indexAt x) x) (coreBack A c f (A.indexAt x) x)
    (coreBack_into A c f hf _ x (A.mem_baseSet_at x))

variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)
  {α : D.V → ℤ} (hα : degree D α = 1)

theorem vertexProduct_compact (r : ℕ) : CompactSpace (vertexProduct D r) := by
  let (v : D.V) : CompactSpace (actualGeometry.space
      (datum (r * D.dimension v) 1 (D.dimension v))) :=
    canonical_compact (datum (r * D.dimension v) 1 (D.dimension v))
      (acyclic _ _ _) (balanced _ _ _) (indivisible _ _ _ (Nat.coprime_one_left _))
  unfold vertexProduct GrassmannFamily
  infer_instance

theorem vertexProduct_separated (r : ℕ) : T2Space (vertexProduct D r) := by
  let (v : D.V) : T2Space (actualGeometry.space
      (datum (r * D.dimension v) 1 (D.dimension v))) :=
    let Q := datum (r * D.dimension v) 1 (D.dimension v)
    KingDimcaExperiment.stableOrbit_t2Space Q.source Q.target Q.dimension Q.weight
  unfold vertexProduct GrassmannFamily
  infer_instance

theorem mixed_source_complement [T2Space Y] (ha : Acyclic D) (hb : Balanced D)
    (hi : Indivisible D) (r : ℕ) :
    let S := mixedBundle D hz P hα r id id
    ∃ n : ℕ, ∃ c : Fin n → vertexPivots D r × Y, ∃ f : Fin n → C(vertexProduct D r × Y,ℝ),
      coreCover S c f ∧
      Continuous (fun p : (vertexProduct D r × Y) × (Fin n → VertexSpace D) =>
        coreProjection S c f p.1 p.2) ∧
      ∀ x, (∀ w, coreProjection S c f x (coreProjection S c f x w) = coreProjection S c f x w) ∧
        Nonempty ((Fin n → VertexSpace D) ≃ₗ[ℂ]
          VertexSpace D × LinearMap.ker (coreProjection S c f x)) := by
  let : CompactSpace Y := presentation_compact D ha hb hi P
  let : CompactSpace (vertexProduct D r) := vertexProduct_compact D r
  let : T2Space (vertexProduct D r) := vertexProduct_separated D r
  let S := mixedBundle D hz P hα r id id
  obtain ⟨n,b,g,hg⟩ := coreCover_exists S
  exact ⟨n,b,g,hg,coreProjection_continuous S b g hg,
    fun x => ⟨coreProjection_idempotent S b g hg x,⟨coreCoordinates S b g hg x⟩⟩⟩

end

end KingWalterExperiment
