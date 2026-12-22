import KingWalterIncidenceModel
import KingWalterComplexPath
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Affine charts through a common projective point. The exceptional
parameters of a complex line joining two representatives in an overlap
lie in the union of two sets of at most one point each. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace KingWalterExperiment
open Module Set Topology
open scoped unitInterval

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

def dualPatch (f : Dual ℂ H) : Set (Projectivization ℂ H) :=
  {x | f x.rep ≠ 0}

theorem dualPatch_mk (f : Dual ℂ H) (v : H) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ dualPatch f ↔ f v ≠ 0 := by
  obtain ⟨c,hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  change f (Projectivization.mk ℂ v hv).rep ≠ 0 ↔ f v ≠ 0
  rw [← hc]
  change f (c.val • v) ≠ 0 ↔ f v ≠ 0
  rw [map_smul,smul_eq_mul]
  exact ⟨fun h hz => h (by rw [hz,mul_zero]),mul_ne_zero c.ne_zero⟩

theorem dualPatch_through (p x : Projectivization ℂ H) :
    ∃ f : Dual ℂ H, f p.rep = 1 ∧ x ∈ dualPatch f := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℂ p.rep_ne_zero
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one ℂ x.rep_ne_zero
  by_cases h : f x.rep = 0
  · refine ⟨(1 - g p.rep) • f + g,?_,?_⟩
    · change (1 - g p.rep) * f p.rep + g p.rep = 1
      rw [hf,mul_one,sub_add_cancel]
    · change (1 - g p.rep) * f x.rep + g x.rep ≠ 0
      rw [h,mul_zero,zero_add,hg]
      exact one_ne_zero
  · exact ⟨f,hf,h⟩

theorem dualPatch_chart [FiniteDimensional ℂ H] (v : H) (f : Dual ℂ H) (hf : f v = 1) :
    IsOpen (dualPatch f) ∧ IsSimplyConnected (dualPatch f) := by
  let e := (LinearEquiv.ofBijective (projectiveSplit v f hf)
    (projectiveSplit_bijective v f hf)).toContinuousLinearEquiv
  have hr : dualPatch f = range (affineLine e) := by
    ext x
    constructor
    · intro hx
      refine ⟨(e x.rep).1⁻¹ • (e x.rep).2,?_⟩
      exact ((affineLine_iff e _ x.rep x.rep_ne_zero).mpr ⟨hx,rfl⟩).trans x.mk_rep
    · rintro ⟨k,rfl⟩
      apply (dualPatch_mk f _ (affineVector_ne e k)).mpr
      change (e (e.symm (1,k))).1 ≠ 0
      rw [e.apply_symm_apply]
      exact one_ne_zero
  rw [hr]
  have he := affineLine_openEmbedding e
  let : ContractibleSpace (range (affineLine e)) :=
    he.isEmbedding.toHomeomorph.symm.contractibleSpace
  exact ⟨he.isOpen_range, (inferInstance : SimplyConnectedSpace (range (affineLine e)))⟩

theorem dualPatch_bad_finite (f : Dual ℂ H) (v w : H) (hv : f v ≠ 0) :
    {t : ℂ | f (v + t • (w - v)) = 0}.Finite := by
  have hs : {t : ℂ | f (v + t • (w - v)) = 0}.Subsingleton := by
    intro a ha b hb
    change f (v + a • (w - v)) = 0 at ha
    change f (v + b • (w - v)) = 0 at hb
    rw [map_add,map_smul,smul_eq_mul] at ha hb
    have hw : f (w - v) ≠ 0 := by
      intro h
      rw [h,mul_zero,add_zero] at ha
      exact hv ha
    exact mul_right_cancel₀ hw (add_left_cancel (ha.trans hb.symm))
  exact hs.finite

theorem dualPatch_inter_joined (f g : Dual ℂ H) (x y : Projectivization ℂ H)
    (hx : x ∈ dualPatch f ∩ dualPatch g) (hy : y ∈ dualPatch f ∩ dualPatch g) :
    JoinedIn (dualPatch f ∩ dualPatch g) x y := by
  let v := fun t : ℂ => x.rep + t • (y.rep - x.rep)
  let S := {t : ℂ | f (v t) = 0} ∪ {t : ℂ | g (v t) = 0}
  have hS : S.Finite := (dualPatch_bad_finite f x.rep y.rep hx.1).union
    (dualPatch_bad_finite g x.rep y.rep hx.2)
  have h₀ : v 0 = x.rep := by simp [v]
  have h₁ : v 1 = y.rep := by
    dsimp only [v]
    rw [one_smul,add_comm,sub_add_cancel]
  have hm₀ : (0 : ℂ) ∈ Sᶜ := by
    change ¬ (f (v 0) = 0 ∨ g (v 0) = 0)
    rw [h₀]
    exact fun h => h.elim hx.1 hx.2
  have hm₁ : (1 : ℂ) ∈ Sᶜ := by
    change ¬ (f (v 1) = 0 ∨ g (v 1) = 0)
    rw [h₁]
    exact fun h => h.elim hy.1 hy.2
  have hd : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  obtain ⟨γ,hγ⟩ := (Set.Countable.isPathConnected_compl_of_one_lt_rank hd hS.countable).joinedIn
    _ hm₀ _ hm₁
  have hv (t : I) : v (γ t) ≠ 0 := by
    intro h
    have hz : f (v (γ t)) = 0 := by rw [h,map_zero]
    exact hγ t (Or.inl hz)
  have hc : Continuous (fun t => v (γ t)) := continuous_const.add
    (γ.continuous.smul continuous_const)
  have hx' : Projectivization.mk ℂ (v (γ 0)) (hv 0) = x := by
    refine Eq.trans ?_ x.mk_rep
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    exact ⟨1,by rw [one_smul,γ.source,h₀]⟩
  have hy' : Projectivization.mk ℂ (v (γ 1)) (hv 1) = y := by
    refine Eq.trans ?_ y.mk_rep
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    exact ⟨1,by rw [one_smul,γ.target,h₁]⟩
  refine ⟨{ toFun := fun t => Projectivization.mk ℂ (v (γ t)) (hv t)
            continuous_toFun := Projectivization.continuous_mk hc hv
            source' := hx'
            target' := hy' },?_⟩
  intro t
  exact ⟨(dualPatch_mk f _ (hv t)).mpr (fun h => hγ t (Or.inl h)),
    (dualPatch_mk g _ (hv t)).mpr (fun h => hγ t (Or.inr h))⟩

end KingWalterExperiment
