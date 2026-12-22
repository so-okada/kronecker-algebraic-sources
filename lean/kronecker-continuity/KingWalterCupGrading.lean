import KingWalterVertexEvaluation

/-! Degree support and nilpotence for the constructed singular cup product.
All support assertions concern the actual rational singular homology duals. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace KingWalterExperiment
open CategoryTheory Module AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits Opposite Simplicial

variable {X : TopCat.{0}}

def dualSupported (P : ℕ → Prop) (a : TotalDual X) : Prop :=
  ∀ n, ¬ P n → a n = 0

def cochainMask (P : ℕ → Prop) (c : AllCochains X) : AllCochains X := by
  classical
  exact fun n => if P n then c n else 0

theorem mask_represents (P : ℕ → Prop) {c : AllCochains X} {a : TotalDual X}
    (hc : RepresentsAll X c a) (ha : dualSupported P a) :
    RepresentsAll X (cochainMask P c) a := by
  classical
  intro n z
  by_cases hn : P n
  · simpa only [cochainMask, ite_eq_left hn] using hc n z
  · simp only [cochainMask, ite_eq_right hn, ha n hn, LinearMap.zero_apply]
    rfl

theorem cochain_degree_ext {c d : AllCochains X} (n : ℕ)
    (h : ∀ σ : simplicesQ X n, simplexValue X c σ = simplexValue X d σ) :
    c n = d n := by
  suffices e : (ModuleCat.ofHom (c n) : (ratChains X).X n ⟶ rationalCoefficients) =
      ModuleCat.ofHom (d n) from congrArg ModuleCat.Hom.hom e
  apply SSet.chainComplex_hom_ext
  intro σ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change c n (generatorQ X σ x) = d n (generatorQ X σ x)
  have aux (f : ℚ →ₗ[ℚ] ℚ) (t : ℚ) : f t = t * f 1 := by
    simpa only [smul_eq_mul, mul_one] using f.map_smul t (1 : ℚ)
  exact (aux ((c n).comp (generatorQ X σ).hom) x).trans
    ((congrArg (fun t : ℚ => x * t) (h σ)).trans
      (aux ((d n).comp (generatorQ X σ).hom) x).symm)

theorem class_zero_of_cochain_zero {c : AllCochains X} {a : TotalDual X}
    (hc : RepresentsAll X c a) (n : ℕ) (hn : c n = 0) : a n = 0 := by
  apply LinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((ratChains X).sc n).homologyπ).mp
    inferInstance v
  have h := hc n z
  rw [hn] at h
  exact h.symm

theorem cup_support (P Q R : ℕ → Prop) (a b : TotalDual X)
    (ha : dualSupported P a) (hb : dualSupported Q b)
    (hadd : ∀ i j, P i → Q j → R (i+j)) :
    dualSupported R (singularCup X a b) := by
  classical
  obtain ⟨c,hc⟩ := singular_cochain_exists X a
  obtain ⟨d,hd⟩ := singular_cochain_exists X b
  have hprod := cup_represents (mask_represents P hc ha) (mask_represents Q hd hb)
  intro n hn
  apply class_zero_of_cochain_zero hprod n
  apply cochain_degree_ext n
  intro σ
  rw [simplex_faceProduct]
  change faceValue X (cochainMask P c) (cochainMask Q d) σ = 0
  unfold faceValue
  apply Finset.sum_eq_zero
  intro i _
  by_cases hp : P i.val
  · have hq : ¬ Q (n-i.val) := by
      intro hq
      apply hn
      have h := hadd i.val (n-i.val) hp hq
      have hi : i.val + (n-i.val) = n := by omega
      rwa [hi] at h
    simp only [simplexValue, cochainMask, ite_eq_right hq, LinearMap.zero_apply, mul_zero]
  · simp only [simplexValue, cochainMask, ite_eq_right hp, LinearMap.zero_apply, zero_mul]

theorem cup_homogeneous (a b : TotalDual X) (p q : ℕ)
    (ha : dualSupported (fun n => n = p) a)
    (hb : dualSupported (fun n => n = q) b) :
    dualSupported (fun n => n = p+q) (singularCup X a b) := by
  exact cup_support _ _ _ a b ha hb (by intro i j hi hj; omega)

theorem singularCup_even (a b : TotalDual X)
    (ha : a ∈ evenDual X) (hb : b ∈ evenDual X) :
    singularCup X a b ∈ evenDual X := by
  have he (u : TotalDual X) (hu : u ∈ evenDual X) : dualSupported Even u := by
    intro n hn
    rcases Nat.even_or_odd n with h | h
    · exact (hn h).elim
    · exact hu n h
  have hs := cup_support Even Even Even a b (he a ha) (he b hb)
    (fun _ _ hi hj => hi.add hj)
  intro n hn
  apply hs n
  rintro ⟨k,hk⟩
  rcases hn with ⟨j,hj⟩
  omega

def cupPower (a : TotalDual X) (n : ℕ) : TotalDual X :=
  Nat.rec (singularUnit X) (fun _ v => singularCup X v a) n

theorem cupPower_support (a : TotalDual X) (ha : a 0 = 0) (n : ℕ) :
    dualSupported (fun k => n ≤ k) (cupPower a n) := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    have hpos : dualSupported (fun k => 1 ≤ k) a := by
      intro k hk
      have h : k = 0 := by omega
      subst k
      exact ha
    change dualSupported (fun k => n+1 ≤ k) (singularCup X (cupPower a n) a)
    exact cup_support (fun k => n ≤ k) (fun k => 1 ≤ k) (fun k => n+1 ≤ k)
      _ _ ih hpos (by intro i j hi hj; omega)

theorem dual_zero_above_support (hX : Admissible X) (a : TotalDual X)
    (n : ℕ) (hn : hX.2.toFinset.sup id < n) : a n = 0 := by
  classical
  have hz : betti X n = 0 := by
    by_contra h
    have hm : n ∈ hX.2.toFinset := hX.2.mem_toFinset.mpr h
    have hb : n ≤ hX.2.toFinset.sup id := Finset.le_sup (f := id) hm
    omega
  let : FiniteDimensional ℚ (Homology X n) := hX.1 n
  let : Subsingleton (Homology X n) := (Module.finrank_zero_iff (R := ℚ)).mp hz
  apply LinearMap.ext
  intro v
  rw [Subsingleton.elim v 0, map_zero, map_zero]

/-- Every positive-degree class has a vanishing iterated cup power on an
admissible space. The exponent is supplied by finite Betti support. -/
theorem cupPower_nilpotent (hX : Admissible X) (a : TotalDual X) (ha : a 0 = 0) :
    ∃ n : ℕ, 0 < n ∧ cupPower a n = 0 := by
  classical
  let N := hX.2.toFinset.sup id + 1
  refine ⟨N, by omega, ?_⟩
  funext k
  by_cases hk : N ≤ k
  · exact dual_zero_above_support hX (cupPower a N) k (by dsimp [N] at hk; omega)
  · exact cupPower_support a ha N k hk

end KingWalterExperiment
