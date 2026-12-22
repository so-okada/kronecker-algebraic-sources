import KingWalterDiagonalSupport

/-! Cocycles represent unique dual classes. A change of representative is
precisely a coboundary, with no finite-dimensionality assumption on chains. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace KingWalterExperiment
open CategoryTheory Module AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment

variable (S : ShortComplex (ModuleCat.{0} ℚ))

theorem cochain_exists (a : Dual ℚ S.homology) :
    ∃ c : Dual ℚ S.X₂, RepresentsDual S a c := by
  have hi := (ModuleCat.mono_iff_injective S.iCycles).mp inferInstance
  have h : LinearMap.ker S.iCycles.hom ≤ LinearMap.ker (a.comp S.homologyπ.hom) := by
    rw [LinearMap.ker_eq_bot.mpr (show Function.Injective S.iCycles.hom from hi)]
    exact bot_le
  exact factor_dual S.iCycles.hom _ h

theorem cochain_closed (a : Dual ℚ S.homology) (c : Dual ℚ S.X₂)
    (hc : RepresentsDual S a c) (v : S.X₁) : c (S.f v) = 0 := by
  have he : S.iCycles (S.toCycles v) = S.f v :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom S.toCycles_i) v
  have hz : S.homologyπ (S.toCycles v) = 0 :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom S.toCycles_comp_homologyπ) v
  rw [← he,hc,hz,map_zero]

theorem cocycle_descends (c : Dual ℚ S.X₂) (hc : ∀ v, c (S.f v) = 0) :
    ∃! a : Dual ℚ S.homology, RepresentsDual S a c := by
  let k : S.cycles ⟶ ModuleCat.of ℚ ℚ := S.iCycles ≫ ModuleCat.ofHom c
  have hk : S.toCycles ≫ k = 0 := by
    unfold k
    rw [← Category.assoc,S.toCycles_i]
    ext v
    exact hc v
  let a := (S.descHomology k hk).hom
  have ha : RepresentsDual S a c := fun z =>
    (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (S.π_descHomology k hk)) z).symm
  refine ⟨a,ha,?_⟩
  intro b hb
  apply LinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance v
  exact (hb z).symm.trans (ha z)

theorem same_class_iff (a : Dual ℚ S.homology) (c d : Dual ℚ S.X₂)
    (hd : RepresentsDual S a d) :
    RepresentsDual S a c ↔ ∃ b : Dual ℚ S.X₃, ∀ x, b (S.g x) = c x - d x := by
  constructor
  · intro hc
    have h : LinearMap.ker S.g.hom ≤ LinearMap.ker (c-d) := by
      intro x hx
      obtain ⟨z,rfl⟩ := cycle_exists S x hx
      change c (S.iCycles z) - d (S.iCycles z) = 0
      rw [hc,hd,sub_self]
    exact factor_dual S.g.hom (c-d) h
  · rintro ⟨b,hb⟩ z
    have hz : S.g (S.iCycles z) = 0 :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom S.iCycles_g) z
    have he := hb (S.iCycles z)
    rw [hz,map_zero,hd] at he
    exact sub_eq_zero.mp he.symm

theorem singular_cochain_exists (X : TopCat.{0}) (a : TotalDual X) :
    ∃ c : AllCochains X, RepresentsAll X c a := by
  choose c hc using fun n => cochain_exists ((ratChains X).sc n) (a n)
  exact ⟨c,hc⟩

end KingWalterExperiment
