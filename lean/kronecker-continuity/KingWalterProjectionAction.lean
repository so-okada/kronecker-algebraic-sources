import KingWalterSlantChain
import KingWalterModelHomotopy

/-! Cup with a closed even cochain followed by integration. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology KroneckerOrdinarySingularEuler Module
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits

variable (X : TopCat.{0}) (n : ℕ) (z : (ratChains X).X n) (hz : ((ratChains X).sc n).g z = 0)
variable {A : TopCat.{0}} (d : AllCochains (TopCat.of (A × X)))

def cupAction : CochainFamily A := fun B f =>
  { toFun := fun c => slantL X n z hz B
      (faceProduct _ (pullC ((appendSpace X).map f) d) (pullC (toBase B X) c))
    map_add' := by intro c e; erw [map_add,face_add_right,map_add]
    map_smul' := by intro r c; erw [map_smul,face_smul_right,map_smul]; rfl }

theorem action_apply (B : TopCat.{0}) (f : B ⟶ A) (c : AllCochains B) :
    cupAction X n z hz d B f c = slantL X n z hz B
      (faceProduct _ (pullC ((appendSpace X).map f) d) (pullC (toBase B X) c)) := rfl

theorem pullC_face {B C : TopCat.{0}} (g : C ⟶ B) (a b : AllCochains B) :
    pullC g (faceProduct B a b) = faceProduct C (pullC g a) (pullC g b) :=
  face_pull g a b

theorem action_natural : overNatural (cupAction X n z hz d) := by
  intro B C f g c
  simp only [action_apply]
  erw [slantL_natural,pullC_face,pullC_comp,pullC_comp,pullC_comp]
  rfl

theorem action_compatible (hc : differentialQ _ d = 0)
    (hs : signQ _ d = d) (hu : slantL X n z hz A d = unitCochain A) :
    modelCompatible (A := A) (fun B f => cupAction X n z hz d B f - LinearMap.id) := by
  refine ⟨?_,?_,?_⟩
  · intro B C f g c
    simp only [LinearMap.sub_apply,LinearMap.id_apply,map_sub]
    exact congrArg (fun t => t - pullC g c) (action_natural X n z hz d B C f g c)
  · intro B f c
    simp only [LinearMap.sub_apply,LinearMap.id_apply,map_sub,action_apply]
    erw [← slantL_d,pullC_d]
    have hd : cobQ _ (pullC ((appendSpace X).map f) d) = 0 :=
      (pullC_d ((appendSpace X).map f) d).symm.trans
        ((congrArg (pullC ((appendSpace X).map f)) hc).trans (map_zero _))
    have he : signQ _ (pullC ((appendSpace X).map f) d) = pullC ((appendSpace X).map f) d :=
      congrArg (pullC ((appendSpace X).map f)) hs
    have hl (Y : TopCat.{0}) (p q : AllCochains Y) :
        differentialQ Y (faceProduct Y p q) =
          faceProduct Y (cobQ Y p) q + faceProduct Y (signQ Y p) (differentialQ Y q) :=
      face_leibniz Y p q
    erw [hl,hd,face_zero_left,zero_add,he]
  · intro B f
    simp only [LinearMap.sub_apply,LinearMap.id_apply,action_apply]
    erw [pullC_unit,face_unit_right,← slantL_natural,hu,pullC_unit,sub_self]

end KingWalterExperiment
