import KingWalterRelativeFrameEval
import KingWalterPointIndex

/-! The actual bundle unit link supplies a nonzero relative functional
at the isolated zero, before mapping any absolute fundamental class.
The argument uses the relative connecting map on a contractible ball
and then the support-preserving frame homotopy. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology Module Metric
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler
open scoped unitInterval Topology

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]

def ballCentre (d : ℝ) (hd : 0 < d) : Metric.ball (0 : E) d :=
  ⟨0,Metric.mem_ball_self hd⟩

theorem ballCentre_homotopy (d : ℝ) (hd : 0 < d) :
    Nonempty ((ContinuousMap.id (Metric.ball (0 : E) d)).Homotopy
      (ContinuousMap.const (Metric.ball (0 : E) d) (ballCentre E d hd))) := by
  let B := Metric.ball (0 : E) d
  let f := fun p : I × B => (1 - p.1.val) • p.2.val
  have hm (p : I × B) : f p ∈ B := by
    have h := convex_ball (0 : E) d p.2.property
      (Metric.mem_ball_self hd) (sub_nonneg.mpr p.1.property.2)
      p.1.property.1 (by ring : (1-p.1.val)+p.1.val=1)
    simpa only [f, smul_zero, add_zero] using h
  have hf : Continuous f :=
    (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      (continuous_subtypeVal.comp continuous_snd)
  refine ⟨{ toFun := fun p => ⟨f p,hm p⟩
            continuous_toFun := hf.subtype_mk _
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x
    apply Subtype.ext
    change f (0,x) = x.val
    simp [f]
  · intro x
    apply Subtype.ext
    change f (1,x) = 0
    simp [f]

/-- Transport the punctured-link calculation to the pair with the
singleton center removed. The link domains in the experiment use
subtypes of the full vector space instead of iterated subtypes. -/
theorem chart_link_relative_surjective (d : ℝ) (hd : 0 < d)
    (k : C(Metric.ball (0 : E) d,E))
    (hk : k ⁻¹' ({0} : Set E) ⊆ {ballCentre E d hd})
    (m : C(linkDomain E d,nonzeroVectors E))
    (hm : ∀ z : linkDomain E d, k ⟨z.val,z.property.1⟩ = (m z).val)
    (n : ℕ) (hn : 0 < n)
    (hu : ∀ μ : Dual ℚ (Homology (TopCat.of (nonzeroVectors E)) n), μ ≠ 0 →
      ∃ z, μ (inducedQ (TopCat.ofHom m) n z) = 1) :
    Function.Surjective (TopPair.singularHomologyMap
      (zeroMapPair k {ballCentre E d hd} hk) rationalCoefficients (n+1)) := by
  let B := Metric.ball (0 : E) d
  let o := ballCentre E d hd
  let P := TopPair.ofSubset (({o} : Set (TopCat.of B))ᶜ)
  let Q := TopPair.ofSubset (({0} : Set (TopCat.of E))ᶜ)
  let f : P ⟶ Q := zeroMapPair k {o} hk
  let : ContractibleSpace P.fst :=
    (convex_ball _ _).contractibleSpace ⟨0,Metric.mem_ball_self hd⟩
  let : ContractibleSpace Q.fst := inferInstanceAs (ContractibleSpace E)
  apply relative_pair_map_surjective f n hn
  let j : TopCat.of (linkDomain E d) ⟶ P.snd :=
    TopCat.ofHom ⟨fun z =>
      ⟨⟨z.val,z.property.1⟩,fun h => z.property.2 (congrArg Subtype.val h)⟩,
      (continuous_subtypeVal.subtype_mk _).subtype_mk _⟩
  let e : TopCat.of (nonzeroVectors E) ⟶ Q.snd :=
    TopCat.ofHom ⟨fun z => ⟨z.val,z.property.2⟩,continuous_subtypeVal.subtype_mk _⟩
  let e' : Q.snd ⟶ TopCat.of (nonzeroVectors E) :=
    TopCat.ofHom ⟨fun z => ⟨z.val,Set.mem_univ _,z.property⟩,
      continuous_subtypeVal.subtype_mk _⟩
  have he : e' ≫ e = 𝟙 _ := by
    apply TopCat.ext
    intro z
    rfl
  have hc : j ≫ TopPair.Hom.snd f = TopCat.ofHom m ≫ e := by
    apply TopCat.ext
    intro z
    apply Subtype.ext
    exact hm z
  have hms : Function.Surjective (inducedQ (TopCat.ofHom m) n) :=
    dual_unit_surjective (inducedQ (TopCat.ofHom m) n) hu
  intro y
  obtain ⟨z,hz⟩ := hms (inducedQ e' n y)
  refine ⟨inducedQ j n z,?_⟩
  rw [inducedQ_comp,hc,← inducedQ_comp,hz,inducedQ_comp,he,inducedQ_id]

variable {Z V ι : Type} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : VectorBundleCore ℂ Z V ι)

def isolatedNorthPair {X : TopCat.{0}} (q : X ⟶ TopCat.of Z) (s : X → V) (a : X)
    (hs : Continuous (fun x => (⟨q x,s x⟩ : A.TotalSpace)))
    (hz : ∀ x, s x = 0 → x = a) :
    TopPair.ofSubset (({a} : Set X)ᶜ) ⟶ TopPair.ofSubset (poleSouthComplement A) :=
  TopPair.ofSubsetMap (TopCat.ofHom (sectionNorth A q s hs))
    (fun x hx => Or.inl (fun h => hx (Set.mem_singleton_iff.mpr (hz x h))))

theorem bundle_point_relative_unit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] {X : TopCat.{0}}
    (q : X ⟶ TopCat.of Z) (s : X → V) (a : X)
    (hs : Continuous (fun x => (⟨q x,s x⟩ : A.TotalSpace)))
    (hz : ∀ x, s x = 0 → x = a) (hl : bundleUnitLink E A q s a)
    (hp : 0 < finrank ℝ V)
    (η : Dual ℚ ((TopPair.ofSubset (poleSouthComplement A)).singularHomology
      rationalCoefficients (finrank ℝ V) : ModuleCat ℚ))
    (hd : ∃ z : Homology (TopCat.of (suspendedFiber V)) (finrank ℝ V),
      η ((TopPair.ofSubset (poleSouthComplement A)).singularHomologyπ
        rationalCoefficients (finrank ℝ V) (inducedQ (poleAt A (q a)) (finrank ℝ V) z)) = 1) :
    ∃ v : (TauCeti.localHomology rationalCoefficients ({a} : Set X)
      (finrank ℝ V) : ModuleCat ℚ),
      η (TopPair.singularHomologyMap (isolatedNorthPair A q s a hs hz)
        rationalCoefficients (finrank ℝ V) v) = 1 := by
  obtain ⟨_,_,d,h₀,b,ho,hb,t,ht,i,m,_,hm,_,hu⟩ := hl
  let B := Metric.ball (0 : E) d
  let o := ballCentre E d h₀
  have hbo : b o = a := hb
  let qB := fun z : B => q (b z)
  have hqB : Continuous qB := q.hom.continuous.comp ho.continuous
  let k : C(B,E) :=
    ⟨fun z => (t z).symm (s (b z)),
      frame_inverse_continuous A qB t hqB ht (fun z => s (b z))
        (hs.comp ho.continuous)⟩
  have hk : k ⁻¹' ({0} : Set E) ⊆ {o} := by
    intro z hz'
    have hz'' : k z = 0 := Set.mem_singleton_iff.mp hz'
    have h : s (b z) = 0 := by
      calc
        _ = t z (k z) := ((t z).apply_symm_apply (s (b z))).symm
        _ = 0 := by rw [hz'',map_zero]
    exact Set.mem_singleton_iff.mpr (ho.injective ((hz (b z) h).trans hbo.symm))
  have hm' (z : linkDomain E d) : k ⟨z.val,z.property.1⟩ = (m z).val := by
    apply (t ⟨z.val,z.property.1⟩).injective
    exact ((t ⟨z.val,z.property.1⟩).apply_symm_apply
      (s (b ⟨z.val,z.property.1⟩))).trans (hm z)
  have hdim : finrank ℝ E = finrank ℝ V := by
    rw [finrank_real_of_complex,finrank_real_of_complex,(t o).finrank_eq]
  let n := finrank ℝ E - 1
  have hn : 0 < n := by
    have he := finrank_real_of_complex E
    dsimp [n]
    omega
  have hnv : finrank ℝ V = n+1 := by dsimp [n]; omega
  have hks : Function.Surjective (TopPair.singularHomologyMap
      (zeroMapPair k {o} hk) rationalCoefficients (finrank ℝ V)) := by
    rw [hnv]
    exact chart_link_relative_surjective E d h₀ k hk m hm' n hn
      (fun μ hμ => by
        obtain ⟨z,_,hz'⟩ := hu μ hμ
        exact ⟨z,hz'⟩)
  obtain ⟨H⟩ := ballCentre_homotopy E d h₀
  have hd' : ∃ z : Homology (TopCat.of (suspendedFiber V)) (finrank ℝ V),
      η ((TopPair.ofSubset (poleSouthComplement A)).singularHomologyπ
        rationalCoefficients (finrank ℝ V) (inducedQ (poleAt A (qB o)) (finrank ℝ V) z)) = 1 := by
    have hq : qB o = q a := congrArg q hbo
    rw [hq]
    exact hd
  obtain ⟨w,hw⟩ := frameNorth_relative_unit A qB t hqB ht o H k {o} hk
    (finrank ℝ V) hks η hd'
  let j : TopPair.ofSubset (({o} : Set (TopCat.of B))ᶜ) ⟶
      TopPair.ofSubset (({a} : Set X)ᶜ) :=
    TopPair.ofSubsetMap (TopCat.ofHom ⟨b,ho.continuous⟩) (by
      intro z h hz'
      exact h (Set.mem_singleton_iff.mpr (ho.injective
        ((Set.mem_singleton_iff.mp hz').trans hbo.symm))))
  have hfac : j ≫ isolatedNorthPair A q s a hs hz =
      frameNorthParamPair A qB t hqB ht (ContinuousMap.id B) k {o} hk := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro z
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun v : V => (⟨q (b z),v⟩ : A.TotalSpace))
        ((t z).apply_symm_apply (s (b z))).symm
    · rfl
  refine ⟨TopPair.singularHomologyMap j rationalCoefficients (finrank ℝ V) w,?_⟩
  change η ((TopPair.singularHomologyMap j rationalCoefficients (finrank ℝ V) ≫
    TopPair.singularHomologyMap (isolatedNorthPair A q s a hs hz)
      rationalCoefficients (finrank ℝ V)) w) = 1
  rw [← TopPair.singularHomologyMap_comp,hfac]
  exact hw

end KingWalterExperiment
