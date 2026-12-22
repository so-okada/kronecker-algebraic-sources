import KroneckerReinekeFactorRows

/-! Equal-slope subobjects and quotients, in coordinates. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Reineke.Factors
open Module KroneckerFiniteQuiverHom KroneckerReflectionPairModel
variable {m a b x y u v : ℕ}

theorem comap_dim (p : Space x →ₗ[ℂ] Space u) (hp : Function.Surjective p)
    (L : Submodule ℂ (Space u)) :
    finrank ℂ (L.comap p) = finrank ℂ L + finrank ℂ (LinearMap.ker p) := by
  let A := L.comap p
  have h : LinearMap.ker p ≤ A := by
    intro z hz
    change p z ∈ L
    rw [show p z = 0 from hz]
    exact L.zero_mem
  have he := (p.domRestrict A).finrank_range_add_finrank_ker
  have hr : LinearMap.range (p.domRestrict A) = L := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact w.property
    · intro hz
      obtain ⟨w,rfl⟩ := hp z
      exact ⟨⟨w,hz⟩,rfl⟩
  have hk : finrank ℂ (LinearMap.ker (p.domRestrict A)) = finrank ℂ (LinearMap.ker p) :=
    (Submodule.comapSubtypeEquivOfLe h).finrank_eq
  rw [hr,hk] at he
  exact he.symm

theorem weak_sub {M : PairRep m x y} (hm : Weak a b M)
    (S : PairRep m u v) (i : Space u →ₗ[ℂ] Space x) (j : Space v →ₗ[ℂ] Space y)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hc : ∀ k z, j (S k z) = M k (i z)) : Weak a b S := by
  intro A B h
  have he : PairInvariant M (A.map i) (B.map j) := by
    rintro k _ ⟨z,hz,rfl⟩
    exact ⟨S k z,h k z hz,hc k z⟩
  rw [(A.equivMapOfInjective i hi).finrank_eq,(B.equivMapOfInjective j hj).finrank_eq]
  exact hm _ _ he

theorem weak_quot {M : PairRep m x y} (hm : Weak a b M)
    (T : PairRep m u v) (p : Space x →ₗ[ℂ] Space u) (q : Space y →ₗ[ℂ] Space v)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hc : ∀ k z, q (M k z) = T k (p z))
    (he : b * finrank ℂ (LinearMap.ker p) = a * finrank ℂ (LinearMap.ker q)) :
    Weak a b T := by
  intro A B h
  have hi : PairInvariant M (A.comap p) (B.comap q) := by
    intro k z hz
    change q (M k z) ∈ B
    rw [hc]
    exact h k _ hz
  have hd := hm _ _ hi
  rw [comap_dim p hp,comap_dim q hq,Nat.mul_add,Nat.mul_add,he] at hd
  exact Nat.le_of_add_le_add_right hd

abbrev dim (U : Submodule ℂ (Space x)) := finrank ℂ U
abbrev codim (U : Submodule ℂ (Space x)) := finrank ℂ (Space x ⧸ U)

def basis (U : Submodule ℂ (Space x)) : Space (dim U) ≃ₗ[ℂ] U :=
  LinearEquiv.ofFinrankEq _ _ (by simp [Space,dim])

def cobasis (U : Submodule ℂ (Space x)) : (Space x ⧸ U) ≃ₗ[ℂ] Space (codim U) :=
  LinearEquiv.ofFinrankEq _ _ (by simp [Space,codim])

def incl (U : Submodule ℂ (Space x)) := U.subtype.comp (basis U).toLinearMap
def out (U : Submodule ℂ (Space x)) := (cobasis U).toLinearMap.comp U.mkQ

theorem incl_inj (U : Submodule ℂ (Space x)) : Function.Injective (incl U) :=
  Subtype.val_injective.comp (basis U).injective

theorem out_surj (U : Submodule ℂ (Space x)) : Function.Surjective (out U) :=
  (cobasis U).surjective.comp U.mkQ_surjective

theorem out_ker (U : Submodule ℂ (Space x)) : LinearMap.ker (out U) = U := by
  ext z
  change cobasis U (U.mkQ z) = 0 ↔ z ∈ U
  rw [← map_zero (cobasis U), (cobasis U).injective.eq_iff]
  change z ∈ LinearMap.ker U.mkQ ↔ _
  rw [Submodule.ker_mkQ]

theorem exact_at (U : Submodule ℂ (Space x)) (z : Space x) (hz : out U z = 0) :
    ∃ w, incl U w = z := by
  have hu : z ∈ U := by rw [← out_ker U]; exact hz
  exact ⟨(basis U).symm ⟨z,hu⟩,congrArg Subtype.val ((basis U).apply_symm_apply ⟨z,hu⟩)⟩

variable {M : PairRep m x y} {U : Submodule ℂ (Space x)} {W : Submodule ℂ (Space y)}

def sub (h : PairInvariant M U W) : PairRep m (dim U) (dim W) :=
  fun k => (basis W).symm.toLinearMap.comp
    (((M k).comp (incl U)).codRestrict W (fun z => h k _ ((basis U) z).property))

theorem sub_square (h : PairInvariant M U W) (k : Fin m) (z : Space (dim U)) :
    incl W (sub h k z) = M k (incl U z) :=
  congrArg Subtype.val ((basis W).apply_symm_apply ⟨M k (incl U z),h k _ ((basis U) z).property⟩)

def quot (h : PairInvariant M U W) : PairRep m (codim U) (codim W) :=
  fun k => (cobasis W).toLinearMap.comp
    ((U.mapQ W (M k) (fun z hz => h k z hz)).comp (cobasis U).symm.toLinearMap)

theorem quot_square (h : PairInvariant M U W) (k : Fin m) (z : Space x) :
    out W (M k z) = quot h k (out U z) := by
  change _ = cobasis W (U.mapQ W (M k) (fun z hz => h k z hz) ((cobasis U).symm (cobasis U (U.mkQ z))))
  rw [LinearEquiv.symm_apply_apply]
  rfl

end Reineke.Factors
