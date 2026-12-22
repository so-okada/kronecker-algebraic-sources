import KingWalterSuspension

/-! The induction step for a punctured neighbourhood with k real normal coordinates. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace KingWalterExperiment
open Module KroneckerOrdinarySingularEuler KingDimcaExperiment
open DifferentialGeometry.Homology

def PunctureRanks (X : Type) [TopologicalSpace X] : ℕ → Prop
  | 0 => IsEmpty X
  | r + 1 => SphereRanks X r

theorem punctureRanks_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {k : ℕ} (e : X ≃ₜ Y) (h : PunctureRanks Y k) : PunctureRanks X k := by
  cases k with
  | zero => exact ⟨fun x => (show IsEmpty Y from h).false (e x)⟩
  | succ r => exact sphereRanks_homeo e h

theorem two_contractible_ranks (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hc : ∀ x : X, x ∈ U ∨ x ∈ V)
    [ContractibleSpace U] [ContractibleSpace V]
    (k : ℕ) (hi : PunctureRanks (U ∩ V : Set X) k) :
    SphereRanks X k := by
  let I := TopCat.of (U ∩ V : Set X)
  have hai : Admissible I := by
    cases k with
    | zero =>
      let : IsEmpty I := hi
      exact empty_admissible I
    | succ r => exact (show SphereRanks I r from hi).1
  have ha := admissible_of_two_open_cover X U V hU hV hc
    (contractible_admissible _) (contractible_admissible _) hai
  have hr := suspension_ranks X U V hU hV hc hai
  refine ⟨ha, ?_⟩
  change ∀ n : ℕ, betti X n = (if n = 0 then 1 else 0) + (if n = k then 1 else 0)
  cases k with
  | zero =>
    let : IsEmpty I := hi
    have h0 : betti X 0 ≤ 2 := by
      let Y := TopCat.of U
      let Z := TopCat.of V
      let : FiniteDimensional ℚ (Homology Y 0) := (contractible_admissible Y).1 0
      let : FiniteDimensional ℚ (Homology Z 0) := (contractible_admissible Z).1 0
      let f : (Homology Y 0 × Homology Z 0) →ₗ[ℚ] Homology X 0 :=
        singularMayerVietorisSumMap rationalCoefficients X U V 0
      have hf : Function.Surjective f :=
        singularMayerVietorisSumMap_zero_surjective rationalCoefficients X U V hc
      have h : betti X 0 ≤ betti Y 0 + betti Z 0 := by
        unfold betti
        rw [← Module.finrank_prod]
        have hf' := f.finrank_range_add_finrank_ker
        rw [LinearMap.range_eq_top.mpr hf, finrank_top] at hf'
        exact Nat.le.intro hf'
      simpa only [contractible_betti Y, contractible_betti Z, ite_true] using h
    have hr0 := hr 0
    rw [betti_empty I] at hr0
    simp at hr0
    have htwo : betti X 0 = 2 := by omega
    intro n
    cases n with
    | zero => simp [htwo]
    | succ n =>
      have hb := hr n
      rw [betti_empty I, htwo] at hb
      cases n <;> simpa using hb
  | succ r =>
    have hs : SphereRanks I r := hi
    have hn : (U ∩ V : Set X).Nonempty := by
      by_contra h
      let : IsEmpty I := ⟨fun x => h ⟨x.val,x.property⟩⟩
      have h0 := hs.2 0
      rw [betti_empty I] at h0
      simp only [↓reduceIte] at h0
      omega
    have hpc : IsPathConnected (U ∪ V) :=
      (isPathConnected_iff_pathConnectedSpace.mpr inferInstance).union
        (isPathConnected_iff_pathConnectedSpace.mpr inferInstance) hn
    have hu : U ∪ V = Set.univ := Set.eq_univ_of_forall hc
    rw [hu] at hpc
    let : PathConnectedSpace X := pathConnectedSpace_iff_univ.mpr hpc
    intro n
    cases n with
    | zero => simp [path_betti_zero X]
    | succ n =>
      have hb := hr n
      rw [hs.2 n, path_betti_zero X] at hb
      cases n with
      | zero =>
        cases r <;> simp at hb ⊢ <;> omega
      | succ m => simpa using hb

theorem union_sphere_ranks {X : Type} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) [ContractibleSpace U] [ContractibleSpace V]
    (k : ℕ) (hi : PunctureRanks (U ∩ V : Set X) k) :
    SphereRanks (U ∪ V : Set X) k := by
  let Y := TopCat.of (U ∪ V : Set X)
  let U' : Set Y := Subtype.val ⁻¹' U
  let V' : Set Y := Subtype.val ⁻¹' V
  let : ContractibleSpace U' :=
    (subsetPreimageHomeomorph (U ∪ V) U Set.subset_union_left).contractibleSpace_iff.mpr
      inferInstance
  let : ContractibleSpace V' :=
    (subsetPreimageHomeomorph (U ∪ V) V Set.subset_union_right).contractibleSpace_iff.mpr
      inferInstance
  have hi' : PunctureRanks (U' ∩ V' : Set Y) k :=
    punctureRanks_homeo (subsetPreimageHomeomorph (U ∪ V) (U ∩ V)
      (Set.inter_subset_left.trans Set.subset_union_left)) hi
  exact two_contractible_ranks Y U' V' (hU.preimage continuous_subtypeVal)
    (hV.preimage continuous_subtypeVal) (fun x => x.property) k hi'

end KingWalterExperiment
