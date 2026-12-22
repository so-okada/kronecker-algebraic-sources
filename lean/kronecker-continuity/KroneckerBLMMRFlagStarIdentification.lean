import KroneckerBLMMRFlagStarCompact

/-!
# The normalized locus of the auxiliary quiver

The leg arrows in this locus are the fixed coordinate inclusions.
Stability of the full family is precisely filtered stability. For all
steps present, isomorphisms of families are precisely filtered
isomorphisms on the central vertices with the forced restrictions
on the legs.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace BLMMRPrimitive.Flags
open Module
open KroneckerFiniteQuiverHom (Stable Iso Space)
variable {m : ℕ} {R : Finset Label} {θ : Parameter} {A B : Blocks m R R}

theorem test_stable_iff (hp : ∀ i ∈ θ.steps, 0 < θ.coeff i) :
    Stable (starWeight θ) (starRep (testFamily θ A)) ↔ θ.Stable A := by
  refine ⟨fun h => ⟨?_,?_⟩,stable_testFamily hp⟩
  · rw [← profile_weight θ, profile_top]
    exact h.1
  intro U hi hn hu
  obtain ⟨W,hW⟩ := subrep_of_profile θ A (profile θ U) ⟨U,hi,fun _ => rfl,fun _ => le_rfl⟩
  have hle (v : TestVertex θ) : profile θ U v ≤ testDim θ R v := by
    rw [← hW v]
    simpa only [Space,finrank_pi,Fintype.card_fin] using (W.space v).finrank_le
  have hne : profile θ U ≠ 0 := by
    intro he
    apply hn
    funext t
    exact Submodule.finrank_eq_zero.mp (congrFun he (.inl t))
  have hproper : profile θ U ≠ testDim θ R := by
    intro he
    apply hu
    funext t
    apply Submodule.eq_top_of_finrank_eq
    have ht : finrank ℂ (U t) = size t R := congrFun he (.inl t)
    simpa [Fibre,size] using ht
  obtain ⟨i,hi'⟩ := Function.ne_iff.mp hne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hproper
  have hz : 0 < ∑ v, profile θ U v := lt_of_lt_of_le (Nat.pos_of_ne_zero hi')
    (Finset.single_le_sum (f := profile θ U) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hf : (∑ v, profile θ U v) < ∑ v, testDim θ R v :=
    Finset.sum_lt_sum (fun v _ => hle v) ⟨j,Finset.mem_univ _,lt_of_le_of_ne (hle j) hj⟩
  have hs : KroneckerFiniteQuiverHom.size W = ∑ v, profile θ U v :=
    Finset.sum_congr rfl fun v _ => hW v
  have hw := h.2 W (hs.symm ▸ hz) (hs.symm ▸ hf)
  change (∑ v, starWeight θ v * (finrank ℂ (W.space v) : ℤ)) < 0 at hw
  simp only [hW,profile_weight] at hw
  exact hw

private def restr {E : Type} [AddCommGroup E] [Module ℂ E] (P : Submodule ℂ E)
    (g : E ≃ₗ[ℂ] E) (h : ∀ x, g x ∈ P ↔ x ∈ P) : P ≃ₗ[ℂ] P where
  toFun x := ⟨g x,(h _).mpr x.property⟩
  invFun x := ⟨g.symm x,(h _).mp (by rw [g.apply_symm_apply]; exact x.property)⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x)
  right_inv x := Subtype.ext (g.apply_symm_apply x)
  map_add' x y := Subtype.ext (map_add g x.val y.val)
  map_smul' c x := Subtype.ext (map_smul g c x.val)

private theorem extend_filtered (θ : Parameter) (h : FilteredIso A B) :
    Nonempty (Iso (starRep (testFamily θ A)) (starRep (testFamily θ B))) := by
  obtain ⟨g,hg,hi⟩ := h
  let u (t : Bool) := ((centralEquiv R t).symm.trans (g t)).trans (centralEquiv R t)
  let v (t : Bool) (k : ℕ) := ((stepEquiv R t k).symm.trans
    (restr (stepSpace R t k) (g t) (hg t k))).trans (stepEquiv R t k)
  let f : ∀ i : TestVertex θ, Space (testDim θ R i) ≃ₗ[ℂ] Space (testDim θ R i) := fun
    | .inl t => u t
    | .inr i => v i.val.1 i.val.2
  have hu (t : Bool) (x : Fibre R t) :
      f (.inl t) (centralEquiv R t x) = centralEquiv R t (g t x) :=
    congrArg (fun y => centralEquiv R t (g t y)) ((centralEquiv R t).symm_apply_apply x)
  refine ⟨⟨f,?_⟩⟩
  rintro (e | i) x
  · obtain ⟨y,rfl⟩ := (centralEquiv R true).surjective x
    change f (.inl false) ((starRep (testFamily θ A)).arrow (.inl e) (centralEquiv R true y)) =
      (starRep (testFamily θ B)).arrow (.inl e) (f (.inl true) (centralEquiv R true y))
    rw [hu true]
    exact (congrArg (f (.inl false)) (test_central θ A e y)).trans
      ((hu false _).trans ((congrArg (centralEquiv R false) (hi e y)).trans
        (test_central θ B e _).symm))
  · let t := i.val.1
    let k := i.val.2
    obtain ⟨y,rfl⟩ := (stepEquiv R t k).surjective x
    let z := restr (stepSpace R t k) (g t) (hg t k) y
    have hv : f (.inr i) (stepEquiv R t k y) = stepEquiv R t k z :=
      congrArg (fun w => stepEquiv R t k (restr (stepSpace R t k) (g t) (hg t k) w))
        ((stepEquiv R t k).symm_apply_apply y)
    change f (.inl t) ((starRep (testFamily θ A)).arrow (.inr i) (stepEquiv R t k y)) =
      (starRep (testFamily θ B)).arrow (.inr i) (f (.inr i) (stepEquiv R t k y))
    rw [hv]
    exact (congrArg (f (.inl t)) (test_step θ A i y)).trans
      ((hu t y).trans (test_step θ B i z).symm)

private theorem steps_of_jumps (t : Bool) (g : Fibre R t ≃ₗ[ℂ] Fibre R t)
    (h : ∀ k, (t,k) ∈ R → ∀ x ∈ stepSpace R t k, g x ∈ stepSpace R t k) :
    ∀ k x, x ∈ stepSpace R t k → g x ∈ stepSpace R t k := by
  have miss (k : ℕ) (hk : (t,k) ∉ R) (j : ↥(part t R)) : j.val.2 ≠ k := by
    intro he
    obtain ⟨hj,hjt⟩ := Finset.mem_filter.mp j.property
    exact hk ((show j.val = (t,k) from Prod.ext hjt he) ▸ hj)
  intro k
  induction k with
  | zero =>
    by_cases hk : (t,0) ∈ R
    · exact h _ hk
    intro x hx
    have he : x = 0 := funext fun j => hx j (Nat.pos_of_ne_zero (miss _ hk j))
    rw [he,map_zero]
    exact (stepSpace R t 0).zero_mem
  | succ k ih =>
    by_cases hk : (t,k+1) ∈ R
    · exact h _ hk
    intro x hx
    have hx' : x ∈ stepSpace R t k := by
      intro j hj
      have hn := miss _ hk j
      exact hx j (by omega)
    exact fun j hj => ih x hx' j (by omega)

theorem test_iso_iff (he : θ.steps = R) :
    Nonempty (Iso (starRep (testFamily θ A)) (starRep (testFamily θ B))) ↔
      FilteredIso A B := by
  refine ⟨?_,extend_filtered θ⟩
  rintro ⟨f⟩
  let g (t : Bool) := ((centralEquiv R t).trans (f.map (.inl t))).trans (centralEquiv R t).symm
  have hg (t : Bool) (x : Fibre R t) :
      centralEquiv R t (g t x) = f.map (.inl t) (centralEquiv R t x) :=
    (centralEquiv R t).apply_symm_apply _
  have hjump (t : Bool) (k : ℕ) (hk : (t,k) ∈ R) (x : Fibre R t)
      (hx : x ∈ stepSpace R t k) : g t x ∈ stepSpace R t k := by
    let i : ↥θ.steps := ⟨(t,k),by rw [he]; exact hk⟩
    let y : stepSpace R t k := ⟨x,hx⟩
    let z := (stepEquiv R t k).symm (f.map (.inr i) (stepEquiv R t k y))
    have hv : f.map (.inr i) (stepEquiv R t k y) = stepEquiv R t k z :=
      ((stepEquiv R t k).apply_symm_apply _).symm
    have hc : f.map (.inl t) ((starRep (testFamily θ A)).arrow (.inr i) (stepEquiv R t k y)) =
        (starRep (testFamily θ B)).arrow (.inr i) (f.map (.inr i) (stepEquiv R t k y)) :=
      f.commutes (.inr i) _
    rw [hv] at hc
    have heq : g t x = z.val := (centralEquiv R t).injective ((hg t x).trans
      ((congrArg (f.map (.inl t)) (test_step θ A i y).symm).trans (hc.trans (test_step θ B i z))))
    exact heq.symm ▸ z.property
  refine ⟨g,fun t k => Tower.reflects_step (g t) k (steps_of_jumps t (g t) (hjump t) k),?_⟩
  intro e x
  apply (centralEquiv R false).injective
  rw [hg]
  have hc : f.map (.inl false) ((starRep (testFamily θ A)).arrow (.inl e) (centralEquiv R true x)) =
      (starRep (testFamily θ B)).arrow (.inl e) (f.map (.inl true) (centralEquiv R true x)) :=
    f.commutes (.inl e) _
  rw [← hg] at hc
  exact (congrArg (f.map (.inl false)) (test_central θ A e x).symm).trans
    (hc.trans (test_central θ B e (g true x)))

end BLMMRPrimitive.Flags
end
