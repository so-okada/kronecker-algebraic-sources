import KingWalterFaceBoundary

/-! Representative calculus for the product over all degrees, including
the zero outgoing differential in degree zero. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace KingWalterExperiment
open CategoryTheory Module AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits Opposite Simplicial

variable {X : TopCat.{0}} {c d : AllCochains X} {a b : TotalDual X}

theorem incoming_iff (c : AllCochains X) (n : ℕ) :
    (∀ x, c n (((ratChains X).sc n).f x) = 0) ↔
    (∀ x, c n ((ratChains X).d (n+1) n x) = 0) := by
  change (∀ x, c n ((ratChains X).d ((ComplexShape.down ℕ).prev n) n x) = 0) ↔ _
  rw [ChainComplex.prev]

theorem represents_closed (hc : RepresentsAll X c a) : cobQ X c = 0 := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    apply LinearMap.ext
    intro v
    exact (incoming_iff c n).mp (cochain_closed _ _ _ (hc n)) v

theorem closed_represents (hc : cobQ X c = 0) : ∃ a, RepresentsAll X c a := by
  have he (n : ℕ) : ∃! t, RepresentsDual ((ratChains X).sc n) t (c n) := by
    apply cocycle_descends
    apply (incoming_iff c n).mpr
    intro v
    exact DFunLike.congr_fun (congrFun hc (n+1)) v
  choose t ht using fun n => (he n).exists
  exact ⟨t,ht⟩

theorem represents_unique (ha : RepresentsAll X c a) (hb : RepresentsAll X c b) : a = b := by
  funext n
  exact (cocycle_descends ((ratChains X).sc n) (c n)
    (cochain_closed _ _ _ (ha n))).unique (ha n) (hb n)

theorem represents_add (hc : RepresentsAll X c a) (hd : RepresentsAll X d b) :
    RepresentsAll X (c+d) (a+b) := by
  intro n z
  exact congrArg₂ (· + ·) (hc n z) (hd n z)

theorem represents_smul (r : ℚ) (hc : RepresentsAll X c a) :
    RepresentsAll X (r • c) (r • a) := by
  intro n z
  exact congrArg (fun x : ℚ => r * x) (hc n z)

theorem outgoing_iff (hd : RepresentsAll X d a) (n : ℕ) :
    RepresentsDual ((ratChains X).sc n) (a n) (c n) ↔
      ∃ b : Dual ℚ ((ratChains X).X ((ComplexShape.down ℕ).next n)),
        ∀ x, b ((ratChains X).d n ((ComplexShape.down ℕ).next n) x) = c n x - d n x :=
  same_class_iff _ _ _ _ (hd n)

theorem represents_iff_cob (hd : RepresentsAll X d a) :
    RepresentsAll X c a ↔ ∃ e, cobQ X e = c-d := by
  constructor
  · intro hc
    have H (n : ℕ) := (outgoing_iff (c := c) hd n).mp (hc n)
    have hs (n : ℕ) : ∃ u : Dual ℚ ((ratChains X).X n), ∀ x,
        u ((ratChains X).d (n+1) n x) = c (n+1) x - d (n+1) x := by
      have hh := H (n+1)
      rw [ChainComplex.next_nat_succ] at hh
      exact hh
    choose e he using hs
    refine ⟨e, ?_⟩
    funext n
    apply LinearMap.ext
    intro x
    cases n with
    | zero =>
      have hzero := H 0
      rw [ChainComplex.next_nat_zero] at hzero
      obtain ⟨u,hu⟩ := hzero
      have ht := hu x
      rw [(ratChains X).shape 0 0 (by simp)] at ht
      change u 0 = _ at ht
      rw [map_zero] at ht
      exact ht
    | succ n => exact he n x
  · rintro ⟨e,he⟩ n
    apply (outgoing_iff hd n).mpr
    cases n with
    | zero =>
      rw [ChainComplex.next_nat_zero]
      refine ⟨0, fun x => ?_⟩
      exact DFunLike.congr_fun (congrFun he 0) x
    | succ n =>
      rw [ChainComplex.next_nat_succ]
      refine ⟨e n, fun x => ?_⟩
      exact DFunLike.congr_fun (congrFun he (n+1)) x

theorem sign_closed (hc : cobQ X c = 0) : cobQ X (signQ X c) = 0 := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    apply LinearMap.ext
    intro v
    change (-1 : ℚ)^n * cobQ X c (n+1) v = 0
    rw [hc]
    exact mul_zero _

theorem sign_twice (c : AllCochains X) : signQ X (signQ X c) = c := by
  funext n
  simp [signQ, smul_smul, ← mul_pow]

end KingWalterExperiment
