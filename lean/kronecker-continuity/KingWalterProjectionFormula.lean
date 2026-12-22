import KingWalterProjectionAction

/-! Projection formula for a pure even class normalized on the fixed cycle. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology KroneckerOrdinarySingularEuler Module
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits

variable (X : TopCat.{0}) (n : ℕ) (u : ((ratChains X).sc n).cycles)
variable (A : TopCat.{0}) (a : TotalDual (TopCat.of (A × X)))

theorem normalized_cochain (hn : Even n) (hd : ∀ i, i ≠ n → a i = 0)
    (hf : ∀ p : A, pullDual (atFiber A X p) a n (((ratChains X).sc n).homologyπ u) = 1) :
    ∃ d : AllCochains (TopCat.of (A × X)), RepresentsAll _ d a ∧ signQ _ d = d ∧
      slantL X n (((ratChains X).sc n).iCycles u) (cycle_closed X n u) A d = unitCochain A := by
  classical
  obtain ⟨c,hc⟩ := singular_cochain_exists _ a
  let d := cochainMask (fun i => i = n) c
  have h : RepresentsAll _ d a := mask_represents (fun i => i = n) hc hd
  refine ⟨d,h,?_,?_⟩
  · funext i
    by_cases hi : i = n
    · subst i
      change (-1 : ℚ)^n • d n = d n
      rw [hn.neg_one_pow,one_smul]
    · simp [signQ,d,cochainMask,hi]
  · funext k
    cases k with
    | zero =>
      have hr := slant_represents X n _ (cycle_closed X n u) A h
      have he := integrate_unit X n u A a hd hf
      unfold integrateCycle at he
      rw [he] at hr
      exact represents_zero_degree hr (closed_represents (unit_closed A)).choose_spec
    | succ k =>
      apply LinearMap.ext
      intro v
      change d (n+(k+1)) (fixedCycleProductChosen X n _ (cycle_closed X n u) A (k+1) v) = 0
      simp [d,cochainMask]

theorem pullC_identity (Y : TopCat.{0}) (d : AllCochains Y) : pullC (𝟙 Y) d = d := by
  apply simplex_extQ
  intro k σ
  change simplexValue Y (cochainPull (𝟙 Y) d) σ = _
  rw [simplex_pull,TopCat.toSSet.map_id]
  rfl

theorem integrate_cup_base (hn : Even n) (hd : ∀ i, i ≠ n → a i = 0)
    (hf : ∀ p : A, pullDual (atFiber A X p) a n (((ratChains X).sc n).homologyπ u) = 1)
    (b : TotalDual A) :
    integrateCycle X n u A (singularCup _ a (pullDual (toBase A X) b)) = b := by
  obtain ⟨d,hd',hs,hu⟩ := normalized_cochain X n u A a hn hd hf
  obtain ⟨c,hc⟩ := singular_cochain_exists A b
  let z := ((ratChains X).sc n).iCycles u
  have hz := cycle_closed X n u
  let T : CochainFamily A := fun B f => cupAction X n z hz d B f - LinearMap.id
  have ht : modelCompatible T := action_compatible X n z hz d (represents_closed hd') hs hu
  have hr := slant_represents X n z hz A (cup_represents hd' (pull_represents (toBase A X) hc))
  apply sub_eq_zero.mp
  apply model_vanishing T ht (𝟙 A) c (represents_closed hc)
  change RepresentsAll A (cupAction X n z hz d A (𝟙 A) c - c) _
  erw [action_apply,(appendSpace X).map_id,pullC_identity]
  intro k v
  exact congrArg₂ (fun x y : ℚ => x-y) (hr k v) (hc k v)

end KingWalterExperiment
