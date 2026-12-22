import KingWalterFaceClasses
import KingWalterFaceLinear
import KingWalterFaceLeibniz

/-! The Alexander–Whitney multiplication on rational singular homology
duals. Its value on classes is independent of both cochain lifts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace KingWalterExperiment
open CategoryTheory Module AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits Opposite Simplicial

variable {X : TopCat.{0}} {c c' d d' : AllCochains X} {a b t : TotalDual X}

theorem product_closed (hc : RepresentsAll X c a) (hd : RepresentsAll X d b) :
    cobQ X (faceProduct X c d) = 0 := by
  rw [face_leibniz, represents_closed hc, represents_closed hd,
    face_zero_left, face_zero_right, add_zero]

theorem product_independent (hc : RepresentsAll X c a) (hc' : RepresentsAll X c' a)
    (hd : RepresentsAll X d b) (hd' : RepresentsAll X d' b)
    (ht : RepresentsAll X (faceProduct X c d) t) :
    RepresentsAll X (faceProduct X c' d') t := by
  obtain ⟨u,hu⟩ := (represents_iff_cob hc).mp hc'
  obtain ⟨v,hv⟩ := (represents_iff_cob hd).mp hd'
  have hm : RepresentsAll X (faceProduct X c' d) t := by
    apply (represents_iff_cob ht).mpr
    refine ⟨faceProduct X u d, ?_⟩
    rw [face_leibniz,hu,represents_closed hd,face_zero_right,add_zero,face_sub_left]
  apply (represents_iff_cob hm).mpr
  refine ⟨faceProduct X (signQ X c') v, ?_⟩
  rw [face_leibniz,sign_closed (represents_closed hc'),face_zero_left,
    zero_add,sign_twice,hv,face_sub_right]

theorem cup_exists (a b : TotalDual X) :
    ∃ t, ∀ c d, RepresentsAll X c a → RepresentsAll X d b →
      RepresentsAll X (faceProduct X c d) t := by
  obtain ⟨c,hc⟩ := singular_cochain_exists X a
  obtain ⟨d,hd⟩ := singular_cochain_exists X b
  obtain ⟨t,ht⟩ := closed_represents (product_closed hc hd)
  exact ⟨t,fun _ _ hc' hd' => product_independent hc hc' hd hd' ht⟩

def cupValue (a b : TotalDual X) : TotalDual X := (cup_exists a b).choose

theorem cup_represents (hc : RepresentsAll X c a) (hd : RepresentsAll X d b) :
    RepresentsAll X (faceProduct X c d) (cupValue a b) :=
  (cup_exists a b).choose_spec c d hc hd

theorem cup_add_left (a e b : TotalDual X) :
    cupValue (a + e) b = cupValue a b + cupValue e b := by
  obtain ⟨u,ha⟩ := singular_cochain_exists X a
  obtain ⟨v,hb⟩ := singular_cochain_exists X b
  obtain ⟨w,he⟩ := singular_cochain_exists X e
  have h := cup_represents (represents_add ha he) hb
  rw [face_add_left] at h
  exact represents_unique h (represents_add (cup_represents ha hb) (cup_represents he hb))

theorem cup_smul_left (r : ℚ) (a b : TotalDual X) :
    cupValue (r • a) b = r • cupValue a b := by
  obtain ⟨u,ha⟩ := singular_cochain_exists X a
  obtain ⟨v,hb⟩ := singular_cochain_exists X b
  have h := cup_represents (represents_smul r ha) hb
  rw [face_smul_left] at h
  exact represents_unique h (represents_smul r (cup_represents ha hb))

theorem cup_add_right (a e b : TotalDual X) :
    cupValue b (a + e) = cupValue b a + cupValue b e := by
  obtain ⟨u,ha⟩ := singular_cochain_exists X a
  obtain ⟨v,hb⟩ := singular_cochain_exists X b
  obtain ⟨w,he⟩ := singular_cochain_exists X e
  have h := cup_represents hb (represents_add ha he)
  rw [face_add_right] at h
  exact represents_unique h (represents_add (cup_represents hb ha) (cup_represents hb he))

theorem cup_smul_right (r : ℚ) (a b : TotalDual X) :
    cupValue b (r • a) = r • cupValue b a := by
  obtain ⟨u,ha⟩ := singular_cochain_exists X a
  obtain ⟨v,hb⟩ := singular_cochain_exists X b
  have h := cup_represents hb (represents_smul r ha)
  rw [face_smul_right] at h
  exact represents_unique h (represents_smul r (cup_represents hb ha))

def singularCup (X : TopCat.{0}) : DualProduct X where
  toFun a :=
    { toFun := cupValue a
      map_add' := fun b e => cup_add_right b e a
      map_smul' := fun r b => cup_smul_right r b a }
  map_add' a e := LinearMap.ext fun b => cup_add_left a e b
  map_smul' r a := LinearMap.ext fun b => cup_smul_left r a b

theorem singularCup_faces (X : TopCat.{0}) : realizesFaces X (singularCup X) :=
  fun _ _ _ _ hc hd => cup_represents hc hd

end KingWalterExperiment
