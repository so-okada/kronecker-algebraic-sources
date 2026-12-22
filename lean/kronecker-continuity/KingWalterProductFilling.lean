import KingWalterContractFiber

/-! Over a contractible first factor the kernel of projection on singular
chains is acyclic. Fillings can be chosen with identically zero projection. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment

theorem fill_in_kernel {S T : ShortComplex (ModuleCat.{0} ℚ)}
    (p : S ⟶ T) (j : T ⟶ S)
    (hs : ∀ x, p.τ₁ (j.τ₁ x) = x)
    (hi : Function.Injective (ShortComplex.homologyMap p))
    (z : S.X₂) (hz : S.g z = 0) (hp : p.τ₂ z = 0) :
    ∃ w : S.X₁, S.f w = z ∧ p.τ₁ w = 0 := by
  obtain ⟨c,rfl⟩ := cycle_exists S z hz
  have hc : ShortComplex.cyclesMap p c = 0 := by
    apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
    have h : T.iCycles (ShortComplex.cyclesMap p c) = p.τ₂ (S.iCycles c) :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ShortComplex.cyclesMap_i p)) c
    rw [h,hp,map_zero]
  have hπ : S.homologyπ c = 0 := by
    apply hi
    have h : ShortComplex.homologyMap p (S.homologyπ c) =
        T.homologyπ (ShortComplex.cyclesMap p c) :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ShortComplex.homologyπ_naturality p)) c
    rw [h,hc,map_zero,map_zero]
  have hb : S.pOpcycles (S.iCycles c) = 0 := by
    have h : S.homologyι (S.homologyπ c) = S.pOpcycles (S.iCycles c) :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom S.homology_π_ι) c
    rw [← h,hπ,map_zero]
  obtain ⟨w,hw⟩ := (S.moduleCat_pOpcycles_eq_zero_iff _).mp hb
  change S.f w = S.iCycles c at hw
  have ht : T.f (p.τ₁ w) = p.τ₂ (S.f w) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom p.comm₁₂) w
  have hj : S.f (j.τ₁ (p.τ₁ w)) = j.τ₂ (T.f (p.τ₁ w)) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom j.comm₁₂) (p.τ₁ w)
  refine ⟨w - j.τ₁ (p.τ₁ w),?_,?_⟩
  · rw [map_sub,hj,ht,hw,hp,map_zero,sub_zero]
  · rw [map_sub,hs,sub_self]

abbrev chainQ {X Y : TopCat.{0}} (f : X ⟶ Y) :=
  SSet.chainComplexMap (TopCat.toSSet.map f) rationalCoefficients

def productSecond (A X : TopCat.{0}) : TopCat.of (A × X) ⟶ X :=
  TopCat.ofHom ⟨Prod.snd,continuous_snd⟩

theorem product_kernel_fill (A X : TopCat.{0}) [ContractibleSpace A] (n : ℕ)
    (z : (ratChains (TopCat.of (A × X))).X n)
    (hz : ((ratChains (TopCat.of (A × X))).sc n).g z = 0)
    (hp : (chainQ (productSecond A X)).f n z = 0) :
    ∃ w : (ratChains (TopCat.of (A × X))).X (n+1),
      (ratChains (TopCat.of (A × X))).d (n+1) n w = z ∧
      (chainQ (productSecond A X)).f (n+1) w = 0 := by
  let a := Classical.choice (inferInstance : Nonempty A)
  let p := productSecond A X
  let j := atFiber A X a
  let Y := TopCat.of (A × X)
  have hh : (p ≫ j).hom.Homotopic (ContinuousMap.id Y) :=
    (maps_to_contractible (ContinuousMap.const Y a) (toBase A X).hom).prodMk
      (ContinuousMap.Homotopic.refl p.hom)
  have hi : Function.Injective (inducedQ p n) := by
    have hl : Function.LeftInverse (inducedQ j n) (inducedQ p n) := by
      intro x
      rw [inducedQ_comp,inducedQ_homotopic (p ≫ j) (𝟙 Y) hh,inducedQ_id]
    exact hl.injective
  let F := HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) n
  suffices h : ∃ w : (ratChains Y).X ((ComplexShape.down ℕ).prev n),
      (ratChains Y).d ((ComplexShape.down ℕ).prev n) n w = z ∧
      (chainQ p).f ((ComplexShape.down ℕ).prev n) w = 0 by
    have e : (ComplexShape.down ℕ).prev n = n+1 := (ComplexShape.down ℕ).prev_eq' rfl
    rw [e] at h
    exact h
  refine fill_in_kernel (F.map (chainQ p)) (F.map (chainQ j)) ?_ hi z hz hp
  intro x
  let G := (singularChainComplexFunctor (ModuleCat ℚ)).obj rationalCoefficients
  have h : G.map j ≫ G.map p = 𝟙 (G.obj X) := by
    rw [← G.map_comp,show j ≫ p = 𝟙 X from rfl,G.map_id]
  exact DFunLike.congr_fun (congrArg (fun f : G.obj X ⟶ G.obj X => (f.f ((ComplexShape.down ℕ).prev n)).hom) h) x

end KingWalterExperiment
