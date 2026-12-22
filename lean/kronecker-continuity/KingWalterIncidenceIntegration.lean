import KingWalterProjectionFormula
import KingWalterIncidenceSlices

/-! Integrate the incidence class with the projective parameter retained
in the fixed fiber. A normalized top cycle gives the odd vanishing
without any Kunneth or characteristic-class hypotheses. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open KroneckerOrdinarySingularEuler DifferentialGeometry.Homology KingDimcaExperiment
open KroneckerScopedModuli KroneckerApplicationScope

def incidenceAssoc (A Y : TopCat.{0}) (T : Type) [TopologicalSpace T] :
    TopCat.of (A × (Y × T)) ⟶ TopCat.of ((A × Y) × T) :=
  TopCat.ofHom ⟨fun p => ((p.1,p.2.1),p.2.2),
    (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd⟩

def incidenceSecond (B Y : TopCat.{0}) (T : Type) [TopologicalSpace T] :
    TopCat.of ((B × Y) × T) ⟶ Y :=
  TopCat.ofHom ⟨fun p => p.1.2,continuous_fst.snd⟩

theorem incidence_assoc_classifier {Y B : TopCat.{0}} (g : Y ⟶ B)
    (T : Type) [TopologicalSpace T] :
    incidenceAssoc Y Y T ≫ incidenceClassifier g T =
      (appendSpace (TopCat.of (Y × T))).map g ≫ incidenceAssoc B Y T := by
  apply TopCat.ext
  intro p
  rfl

theorem incidence_assoc_first (Y : TopCat.{0}) (T : Type) [TopologicalSpace T] :
    incidenceAssoc Y Y T ≫ (forgetParameter Y T ≫ firstMap Y) =
      toBase Y (TopCat.of (Y × T)) := by
  apply TopCat.ext
  intro p
  rfl

theorem incidence_classifier_second {Y B : TopCat.{0}} (g : Y ⟶ B)
    (T : Type) [TopologicalSpace T] :
    incidenceClassifier g T ≫ incidenceSecond B Y T =
      forgetParameter Y T ≫ secondMap Y := by
  apply TopCat.ext
  intro p
  rfl

theorem incidence_slice_assoc (Y : TopCat.{0}) (T : Type) [TopologicalSpace T] (x : Y) :
    atFiber Y (TopCat.of (Y × T)) x ≫ incidenceAssoc Y Y T = sliceInclusion Y T x := by
  apply TopCat.ext
  intro p
  rfl

theorem incidence_pull_surjective {Y B : TopCat.{0}} (g : Y ⟶ B)
    (T : Type) [TopologicalSpace T] (r : ℕ) (hr : Even r)
    (w : TotalDual (TopCat.of ((B × Y) × T)))
    (hw : ∀ i, i ≠ r → w i = 0)
    (z : Homology (TopCat.of (Y × T)) r)
    (hf : ∀ x : Y, pullDual (sliceInclusion Y T x)
      (pullDual (incidenceClassifier g T) w) r z = 1)
    (hc : ∀ a : TotalDual Y,
      singularCup (incidenceSpace Y T) (pullDual (incidenceClassifier g T) w)
        (pullDual (forgetParameter Y T ≫ firstMap Y) a) =
      singularCup (incidenceSpace Y T) (pullDual (incidenceClassifier g T) w)
        (pullDual (forgetParameter Y T ≫ secondMap Y) a)) :
    Function.Surjective (pullDual g) := by
  let X := TopCat.of (Y × T)
  let d := pullDual (incidenceClassifier g T) w
  let e : (appendSpace X).obj Y ⟶ incidenceSpace Y T := incidenceAssoc Y Y T
  let eB : (appendSpace X).obj B ⟶ TopCat.of ((B × Y) × T) := incidenceAssoc B Y T
  let F := (appendSpace X).map g
  obtain ⟨u,hu⟩ := (ModuleCat.epi_iff_surjective ((ratChains X).sc r).homologyπ).mp
    inferInstance z
  have hdeg (i : ℕ) (hi : i ≠ r) : pullDual e d i = 0 := by
    apply LinearMap.ext
    intro v
    change w i (inducedQ (incidenceClassifier g T) i (inducedQ e i v)) = 0
    rw [hw i hi]
    rfl
  have hfib (x : Y) : pullDual (atFiber Y X x) (pullDual e d) r
      (((ratChains X).sc r).homologyπ u) = 1 := by
    have he : atFiber Y X x ≫ e = sliceInclusion Y T x :=
      incidence_slice_assoc Y T x
    have hv : pullDual (atFiber Y X x) (pullDual e d) =
        pullDual (sliceInclusion Y T x) d :=
      (pullDual_comp (atFiber Y X x) e d).symm.trans
        (congrArg (fun f => pullDual f d) he)
    rw [hv,hu]
    exact hf x
  intro a
  let v := singularCup _ w (pullDual (incidenceSecond B Y T) a)
  refine ⟨integrateCycle X r u B (pullDual eB v),?_⟩
  have hh : pullDual F (pullDual eB v) =
      singularCup _ (pullDual e d)
        (pullDual e (pullDual (forgetParameter Y T ≫ secondMap Y) a)) := by
    have hv : pullDual (incidenceClassifier g T) v =
        singularCup _ d (pullDual (forgetParameter Y T ≫ secondMap Y) a) := by
      unfold v
      rw [singularCup_natural,← pullDual_comp,incidence_classifier_second]
    calc
      _ = pullDual e (pullDual (incidenceClassifier g T) v) := by
        exact (pullDual_comp F eB v).symm.trans
          ((congrArg (fun f => pullDual f v) (incidence_assoc_classifier g T).symm).trans
            (pullDual_comp e (incidenceClassifier g T) v))
      _ = _ := by rw [hv,singularCup_natural]
  have hcup : singularCup _ (pullDual e d) (pullDual (toBase Y X) a) =
      singularCup _ (pullDual e d)
        (pullDual e (pullDual (forgetParameter Y T ≫ secondMap Y) a)) := by
    calc
      _ = pullDual e (singularCup _ d
          (pullDual (forgetParameter Y T ≫ firstMap Y) a)) := by
        have he : e ≫ (forgetParameter Y T ≫ firstMap Y) = toBase Y X :=
          incidence_assoc_first Y T
        have hv : pullDual e (pullDual (forgetParameter Y T ≫ firstMap Y) a) =
            pullDual (toBase Y X) a :=
          (pullDual_comp e (forgetParameter Y T ≫ firstMap Y) a).symm.trans
            (congrArg (fun f => pullDual f a) he)
        rw [singularCup_natural,hv]
      _ = pullDual e (singularCup _ d
          (pullDual (forgetParameter Y T ≫ secondMap Y) a)) :=
        congrArg (pullDual e) (hc a)
      _ = _ := singularCup_natural e _ _
  have hs := slant_natural X r (((ratChains X).sc r).iCycles u)
    (cycle_closed X r u) g (pullDual eB v)
  calc
    _ = integrateCycle X r u Y (pullDual F (pullDual eB v)) := hs.symm
    _ = integrateCycle X r u Y (singularCup _ (pullDual e d)
        (pullDual (toBase Y X) a)) :=
      congrArg (integrateCycle X r u Y) (hh.trans hcup.symm)
    _ = a := integrate_cup_base X r u Y (pullDual e d) hr hdeg hfib a

theorem incidence_odd_vanishing {Y B : TopCat.{0}} (g : Y ⟶ B)
    (T : Type) [TopologicalSpace T] (r : ℕ) (hr : Even r)
    (hY : Admissible Y) (hB : evenDual B = ⊤)
    (w : TotalDual (TopCat.of ((B × Y) × T)))
    (hw : ∀ i, i ≠ r → w i = 0)
    (z : Homology (TopCat.of (Y × T)) r)
    (hf : ∀ x : Y, pullDual (sliceInclusion Y T x)
      (pullDual (incidenceClassifier g T) w) r z = 1)
    (hc : ∀ a : TotalDual Y,
      singularCup (incidenceSpace Y T) (pullDual (incidenceClassifier g T) w)
        (pullDual (forgetParameter Y T ≫ firstMap Y) a) =
      singularCup (incidenceSpace Y T) (pullDual (incidenceClassifier g T) w)
        (pullDual (forgetParameter Y T ≫ secondMap Y) a)) :
    ∀ n, Odd n → betti Y n = 0 := by
  apply (evenDual_iff Y hY).mp
  apply top_unique
  intro a _
  obtain ⟨b,rfl⟩ := incidence_pull_surjective g T r hr w hw z hf hc a
  exact pullDual_even g (by rw [hB]; exact Submodule.mem_top)

end KingWalterExperiment
