import KroneckerReinekeWeilProjChart

/-! The topology of the projective spectrum on complex points, using
all regular functions on every affine open, agrees with the ratio tests. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 180000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme HomogeneousLocalization
open Topology TopologicalSpace Set
namespace Reineke.ProjPoints
open KroneckerPublishedModuli Reineke.King
open AlgebraicGeometry.ProjIsoSpecTopComponent
variable {D : Datum}

variable (D) (g : King.Ring D)

theorem eval_coord (p : Chart D g) (u : Away (grade D) g) :
    ComplexPoints.eval ((Scheme.ΓSpecIso (loc D g)).inv u) p (ComplexPoints.mem_top p) =
      coord D g p u := by
  unfold ComplexPoints.eval coord
  rw [ComplexPoints.appLE_top_top_eq_appTop]
  obtain ⟨φ,hφ⟩ := Spec.map_surjective p.hom
  rw [← hφ,Spec.preimage_map,← CommRingCat.comp_apply,Scheme.ΓSpecIso_naturality,
    ← CommRingCat.comp_apply,← Category.assoc,Iso.inv_hom_id,Category.id_comp]

theorem continuous_coord (u : Away (grade D) g) : Continuous fun p => coord D g p u := by
  have h : Continuous (fun p : Chart D g =>
      (⟨p,ComplexPoints.mem_top p⟩ : {q : Chart D g // q.Mem ⊤})) :=
    continuous_id.subtype_mk _
  exact (ComplexPoints.continuous_eval_of_isOpen ⊤ ((Scheme.ΓSpecIso (loc D g)).inv u)
    (y := Spec.map (scalar D g)) |>.comp h).congr fun p => eval_coord D g p u

theorem continuous_chart {Z : Type} [TopologicalSpace Z] (f : Z → Chart D g)
    (h : ∀ u, Continuous fun z => coord D g (f z) u) : Continuous f := by
  let F : Z → {p : Chart D g // p.Mem ⊤} := fun z => ⟨f z,ComplexPoints.mem_top _⟩
  suffices Continuous F from continuous_subtypeVal.comp this
  apply (ComplexPoints.isInducing_evalMap (y := Spec.map (scalar D g))
    (isAffineOpen_top _)).continuous_iff.mpr
  apply continuous_pi
  intro a
  obtain ⟨u,rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (loc D g)).inv).2 a
  exact (h u).congr fun z => (eval_coord D g (f z) u).symm

variable {n : ℕ} (hg : g ∈ grade D n) (hn : 0 < n)

def test (u : Away (grade D) g) (V : Set ℂ) : Set (analytic D) := affineTest g u V
def domain : Set (analytic D) := {x | g ∉ (underlying x).asHomogeneousIdeal}

include hg hn
theorem open_test (u : Away (grade D) g) {V : Set ℂ} (hV : IsOpen V) :
    IsOpen (test D g u V) := by
  apply isOpen_generateFrom_of_mem (g := tests D)
  rw [equal_tests]
  exact ⟨n,g,hn,hg,u,V,hV,rfl⟩

theorem open_domain : IsOpen (domain D g) := by
  have he : domain D g = test D g 0 Set.univ := by
    ext x
    constructor
    · intro hx
      refine ⟨hx,0,Set.mem_univ _,?_⟩
      simp
    · exact fun h => h.1
  rw [he]
  exact open_test D g hg hn _ isOpen_univ

theorem test_preimage (u : Away (grade D) g) (V : Set ℂ) :
    forget ⁻¹' test D g u V =
      enter D g hg hn '' {p | coord D g p u ∈ V} := by
  ext p
  constructor
  · intro hp
    have hr : p ∈ Set.range (enter D g hg hn) := by
      rw [range_enter]
      exact hp.1
    obtain ⟨q,rfl⟩ := hr
    exact ⟨q,(chart_test D g hg hn q u V).mp hp,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact (chart_test D g hg hn q u V).mpr hq

omit hg hn in
theorem continuous_forget : Continuous (forget (D := D)) := by
  apply (continuous_generateFrom_iff (b := tests D)).mpr
  rw [equal_tests]
  rintro _ ⟨n,g,hn,hg,u,V,hV,rfl⟩
  rw [show forget ⁻¹' affineTest g u V = _ from test_preimage D g hg hn u V]
  exact (embedding D g hg hn).isOpenMap _ (hV.preimage (continuous_coord D g u))

theorem lift_exists (x : domain D g) :
    ∃ p, forget (enter D g hg hn p) = x.val := by
  obtain ⟨q,hq⟩ := forget_surjective D x.val
  have h : q ∈ Set.range (enter D g hg hn) := by
    rw [range_enter]
    change forget q ∈ domain D g
    rw [hq]
    exact x.property
  obtain ⟨p,rfl⟩ := h
  exact ⟨p,hq⟩

def lift (hg : g ∈ grade D n) (hn : 0 < n) (x : domain D g) : Chart D g :=
  (lift_exists D g hg hn x).choose

theorem lift_eq (x : domain D g) : forget (enter D g hg hn (lift D g hg hn x)) = x.val :=
  (lift_exists D g hg hn x).choose_spec

theorem continuous_lift : Continuous (lift D g hg hn) := by
  apply continuous_chart
  intro u
  apply continuous_def.mpr
  intro V hV
  have he : (fun x => coord D g (lift D g hg hn x) u) ⁻¹' V =
      (Subtype.val : domain D g → analytic D) ⁻¹' test D g u V := by
    ext x
    change coord D g (lift D g hg hn x) u ∈ V ↔ x.val ∈ test D g u V
    have h : forget (enter D g hg hn (lift D g hg hn x)) ∈ test D g u V ↔
        coord D g (lift D g hg hn x) u ∈ V := chart_test D g hg hn _ u V
    rw [lift_eq] at h
    exact h.symm
  rw [he]
  exact (open_test D g hg hn u hV).preimage continuous_subtypeVal

omit hg hn
theorem basic_cover (x : analytic D) :
    ∃ (n : ℕ) (g : King.Ring D), 0 < n ∧ g ∈ grade D n ∧ x ∈ domain D g := by
  let c := Proj.affineOpenCover (grade D)
  let i : Σ n : PNat, grade D n := c.idx (underlying x)
  refine ⟨i.1,i.2,i.1.2,i.2.property,?_⟩
  have h : underlying x ∈ (Proj.awayι (grade D) (i.2.val : King.Ring D) i.2.property i.1.2).opensRange :=
    c.covers (underlying x)
  rw [Proj.opensRange_awayι] at h
  exact h

theorem forget_injective : Function.Injective (forget (D := D)) := by
  intro p q e
  obtain ⟨n,g,hn,hg,h⟩ := basic_cover D (forget p)
  have hr : p ∈ Set.range (enter D g hg hn) := by rw [range_enter]; exact h
  have hs : q ∈ Set.range (enter D g hg hn) := by rw [range_enter]; rw [e] at h; exact h
  obtain ⟨p,rfl⟩ := hr
  obtain ⟨q,rfl⟩ := hs
  congr 1
  apply ComplexPoints.ext
  apply Spec.preimage_injective
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro u
  have hq : forget (enter D g hg hn q) ∈ test D g u {coord D g q u} :=
    (chart_test D g hg hn q u _).mpr rfl
  rw [← e] at hq
  exact (chart_test D g hg hn p u _).mp hq

theorem open_forget : IsOpenMap (forget (D := D)) := by
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨n,g,hn,hg,h⟩ := basic_cover D (forget p)
  let f := enter D g hg hn ∘ lift D g hg hn
  have hc : Continuous f := (embedding D g hg hn).continuous.comp (continuous_lift D g hg hn)
  refine ⟨Subtype.val '' (f ⁻¹' U),?_,(open_domain D g hg hn).isOpenMap_subtypeVal _
    (hU.preimage hc),⟨⟨forget p,h⟩,?_,rfl⟩⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨f x,hx,lift_eq D g hg hn x⟩
  · have he : f ⟨forget p,h⟩ = p := forget_injective D (lift_eq D g hg hn _)
    change f _ ∈ U
    rwa [he]

def homeomorph : Points D ≃ₜ analytic D :=
  (Equiv.ofBijective forget ⟨forget_injective D,forget_surjective D⟩).toHomeomorphOfContinuousOpen
    (continuous_forget D) (open_forget D)

end Reineke.ProjPoints
