import KingWalterPoleRelative
import KingWalterPoleFiberRelative
import KingWalterBundleLink
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Relative normalization of the north section. The absolute suspended
fiber pairing yields a unit relative pairing on the vector space at
zero, through the specific north inclusion. The relative connecting
map transfers surjectivity of the punctured-link map to the local map. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler
open scoped Topology

theorem dual_unit_surjective {B C : Type} [AddCommGroup B] [Module ℚ B]
    [AddCommGroup C] [Module ℚ C] (f : B →ₗ[ℚ] C)
    (h : ∀ μ : Dual ℚ C, μ ≠ 0 → ∃ z, μ (f z) = 1) :
    Function.Surjective f := by
  apply LinearMap.dualMap_injective_iff.mp
  intro μ ν he
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨z,hz⟩ := h (μ-ν) hn
  have hw : μ (f z) = ν (f z) := DFunLike.congr_fun he z
  change μ (f z) - ν (f z) = 1 at hz
  rw [hw,sub_self] at hz
  exact zero_ne_one hz

/-- For two contractible ambient spaces in positive link degree, a
surjective map of the punctured parts gives a surjective relative map. -/
theorem relative_pair_map_surjective {P Q : TopPair.{0}}
    [ContractibleSpace P.fst] [ContractibleSpace Q.fst]
    (f : P ⟶ Q) (n : ℕ) (hn : 0 < n)
    (hs : Function.Surjective (inducedQ (TopPair.Hom.snd f) n)) :
    Function.Surjective (TopPair.singularHomologyMap f rationalCoefficients (n+1)) := by
  let : Subsingleton ((TopPair.toSSetPair.obj P).right.homology
    rationalCoefficients n : ModuleCat ℚ) :=
    contractible_homology_subsingleton P.fst n hn
  let : Subsingleton ((TopPair.toSSetPair.obj P).right.homology
    rationalCoefficients (n+1) : ModuleCat ℚ) :=
    contractible_homology_subsingleton P.fst (n+1) (Nat.succ_pos n)
  let : Subsingleton ((TopPair.toSSetPair.obj Q).right.homology
    rationalCoefficients n : ModuleCat ℚ) :=
    contractible_homology_subsingleton Q.fst n hn
  let : Subsingleton ((TopPair.toSSetPair.obj Q).right.homology
    rationalCoefficients (n+1) : ModuleCat ℚ) :=
    contractible_homology_subsingleton Q.fst (n+1) (Nat.succ_pos n)
  have hP : Function.Bijective (P.singularHomologyδ rationalCoefficients (n+1) n (by rfl)) :=
    relative_connecting_bijective (TopPair.toSSetPair.obj P) n
  have hQ : Function.Bijective (Q.singularHomologyδ rationalCoefficients (n+1) n (by rfl)) :=
    relative_connecting_bijective (TopPair.toSSetPair.obj Q) n
  intro z
  obtain ⟨y,hy⟩ := hs (Q.singularHomologyδ rationalCoefficients (n+1) n (by rfl) z)
  obtain ⟨w,hw⟩ := hP.2 y
  refine ⟨w,hQ.1 ?_⟩
  have hnat := ConcreteCategory.congr_hom
    (TopPair.singularHomologyδ_naturality rationalCoefficients f (n+1) n (by rfl)) w
  change inducedQ (TopPair.Hom.snd f) n
      (P.singularHomologyδ rationalCoefficients (n+1) n (by rfl) w) =
    Q.singularHomologyδ rationalCoefficients (n+1) n (by rfl)
      (TopPair.singularHomologyMap f rationalCoefficients (n+1) w) at hnat
  exact hnat.symm.trans ((congrArg (inducedQ (TopPair.Hom.snd f) n) hw).trans hy)

def northFiberPair (V : Type) [NormedAddCommGroup V] :
    TopPair.ofSubset (({0} : Set (TopCat.of V))ᶜ) ⟶
      TopPair.ofSubset ((northRay V)ᶜ : Set (TopCat.of (suspendedFiber V))) :=
  TopPair.ofSubsetMap (TopCat.ofHom (northFiber V))
    (fun _ h hs => h (northFiber_support V hs))

theorem northFiberPair_iso (V : Type) [NormedAddCommGroup V] (r : ℕ) :
    IsIso (TopPair.singularHomologyMap (northFiberPair V) rationalCoefficients r) := by
  change IsIso (TauCeti.localHomologyMap rationalCoefficients (northFiber V)
    (northFiber_support V) r)
  exact northFiber_localIso V r

variable {Z V ι : Type} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : VectorBundleCore ℂ Z V ι)

theorem poleAt_maps_south (x : Z) :
    Set.MapsTo (poleAt A x) (northRay V)ᶜ (poleSouthComplement A) := by
  intro p hp
  rw [northRay_compl] at hp
  rcases hp with hv | hr
  · exact Or.inl hv
  · right
    change p.val.2 < 0
    change 0 < -1 * p.val.2 at hr
    linarith

def poleAtPair (x : Z) :
    TopPair.ofSubset ((northRay V)ᶜ : Set (TopCat.of (suspendedFiber V))) ⟶
      TopPair.ofSubset (poleSouthComplement A) :=
  TopPair.ofSubsetMap (poleAt A x) (poleAt_maps_south A x)

theorem poleFiber_relative_eval (x : Z) (r : ℕ)
    (η : Dual ℚ ((TopPair.ofSubset (poleSouthComplement A)).singularHomology
      rationalCoefficients r : ModuleCat ℚ))
    (hd : ∃ z : Homology (TopCat.of (suspendedFiber V)) r,
      η ((TopPair.ofSubset (poleSouthComplement A)).singularHomologyπ
        rationalCoefficients r (inducedQ (poleAt A x) r z)) = 1) :
    ∃ v : (TauCeti.localHomology rationalCoefficients ({0} : Set V) r : ModuleCat ℚ),
      η (TopPair.singularHomologyMap (northFiberPair V ≫ poleAtPair A x)
        rationalCoefficients r v) = 1 := by
  let P := TopPair.ofSubset ((northRay V)ᶜ : Set (TopCat.of (suspendedFiber V)))
  let Q := TopPair.ofSubset (poleSouthComplement A)
  let N := TopPair.singularHomologyMap (northFiberPair V) rationalCoefficients r
  let : IsIso N := northFiberPair_iso V r
  obtain ⟨z,hz⟩ := hd
  obtain ⟨v,hv⟩ := ((ConcreteCategory.isIso_iff_bijective N).1 inferInstance).2
    (P.singularHomologyπ rationalCoefficients r z)
  have heq : TopPair.singularHomologyMap (poleAtPair A x) rationalCoefficients r
      (P.singularHomologyπ rationalCoefficients r z) =
      Q.singularHomologyπ rationalCoefficients r (inducedQ (poleAt A x) r z) := by
    exact (ConcreteCategory.congr_hom
      (TopPair.singularHomologyπ_naturality (poleAtPair A x) rationalCoefficients r) z).symm
  refine ⟨v,?_⟩
  rw [TopPair.singularHomologyMap_comp]
  change η (TopPair.singularHomologyMap (poleAtPair A x) rationalCoefficients r (N v)) = 1
  rw [hv,heq]
  exact hz

/-- The relative north section, with support exactly at the section zeros. -/
def sectionNorth {X : Type} [TopologicalSpace X]
    (q : X → Z) (s : X → V) (hs : Continuous (fun p => (⟨q p,s p⟩ : A.TotalSpace))) :
    C(X,poleSpace A) :=
  ⟨fun p => ⟨(⟨q p,s p⟩,1),Or.inr one_ne_zero⟩,
    (hs.prodMk continuous_const).subtype_mk _⟩

def sectionNorthPair {X : Type} [TopologicalSpace X]
    (q : X → Z) (s : X → V) (hs : Continuous (fun p => (⟨q p,s p⟩ : A.TotalSpace))) :
    TopPair.ofSubset ({p : TopCat.of X | s p ≠ 0}) ⟶
      TopPair.ofSubset (poleSouthComplement A) :=
  TopPair.ofSubsetMap (TopCat.ofHom (sectionNorth A q s hs))
    (fun _ h => Or.inl h)

end KingWalterExperiment
