import KingWalterProductCycles

/-! The product with a fixed rational cycle induces natural linear maps
on homology. Only the middle component of a short-complex map matters. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits

theorem shifted_short_map (C D : ChainComplex (ModuleCat.{0} ℚ) ℕ) (n : ℕ)
    (P : ∀ k, C.X k ⟶ D.X (n+k))
    (hb : ∀ k, P (k+1) ≫ D.d (n+k+1) (n+k) = C.d (k+1) k ≫ P k)
    (h₀ : P 0 ≫ (D.sc n).g = 0) (k : ℕ) :
    ∃ f : C.sc k ⟶ D.sc (n+k), f.τ₂ = P k := by
  have hl : ∃ a : (C.sc k).X₁ ⟶ (D.sc (n+k)).X₁,
      a ≫ (D.sc (n+k)).f = (C.sc k).f ≫ P k := by
    let c := ComplexShape.down ℕ
    change ∃ a : C.X (c.prev k) ⟶ D.X (c.prev (n+k)),
      a ≫ D.d (c.prev (n+k)) (n+k) = C.d (c.prev k) k ≫ P k
    have e (i : ℕ) : c.prev i = i+1 := c.prev_eq' rfl
    rw [e k,e (n+k)]
    exact ⟨P (k+1),hb k⟩
  have hr : ∃ b : (C.sc k).X₃ ⟶ (D.sc (n+k)).X₃,
      P k ≫ (D.sc (n+k)).g = (C.sc k).g ≫ b := by
    cases k with
    | zero =>
      refine ⟨0,?_⟩
      rw [comp_zero]
      exact h₀
    | succ k =>
      change ∃ b : C.X ((ComplexShape.down ℕ).next (k+1)) ⟶
          D.X ((ComplexShape.down ℕ).next (n+k+1)),
        P (k+1) ≫ D.d (n+k+1) ((ComplexShape.down ℕ).next (n+k+1)) =
          C.d (k+1) ((ComplexShape.down ℕ).next (k+1)) ≫ b
      rw [ChainComplex.next_nat_succ,ChainComplex.next_nat_succ]
      exact ⟨P k,hb k⟩
  obtain ⟨a,ha⟩ := hl
  obtain ⟨b,hb'⟩ := hr
  exact ⟨ShortComplex.homMk a (P k) b ha hb',rfl⟩

theorem middle_homology {S T : ShortComplex (ModuleCat.{0} ℚ)}
    (f g : S ⟶ T) (h : f.τ₂ = g.τ₂) :
    ShortComplex.homologyMap f = ShortComplex.homologyMap g := by
  apply (cancel_mono T.homologyι).mp
  apply (cancel_epi S.homologyπ).mp
  rw [ShortComplex.π_homologyMap_ι,ShortComplex.π_homologyMap_ι,h]

theorem middle_square {S T U V : ShortComplex (ModuleCat.{0} ℚ)}
    (l : S ⟶ T) (b : T ⟶ V) (a : S ⟶ U) (r : U ⟶ V)
    (e : (l ≫ b).τ₂ = (a ≫ r).τ₂) (x : S.homology) :
    ShortComplex.homologyMap b (ShortComplex.homologyMap l x) =
      ShortComplex.homologyMap r (ShortComplex.homologyMap a x) := by
  have h := middle_homology _ _ e
  rw [ShortComplex.homologyMap_comp,ShortComplex.homologyMap_comp] at h
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x

variable (X : TopCat.{0}) (n : ℕ) (z : (ratChains X).X n) (hz : ((ratChains X).sc n).g z = 0)

def productShort (A : TopCat.{0}) (k : ℕ) :=
  Classical.choose (shifted_short_map (ratChains A) (ratChains (TopCat.of (A × X))) n
    (fixedCycleProductChosen X n z hz A) (fixedCycleProductChosen_boundary X n z hz A)
    (fixedCycleProductChosen_zero_cycle X n z hz A) k)

theorem productShort_middle (A : TopCat.{0}) (k : ℕ) :
    (productShort X n z hz A k).τ₂ = fixedCycleProductChosen X n z hz A k :=
  Classical.choose_spec (shifted_short_map (ratChains A) (ratChains (TopCat.of (A × X))) n
    (fixedCycleProductChosen X n z hz A) (fixedCycleProductChosen_boundary X n z hz A)
    (fixedCycleProductChosen_zero_cycle X n z hz A) k)

def productHomology (A : TopCat.{0}) (k : ℕ) :
    Homology A k →ₗ[ℚ] Homology (TopCat.of (A × X)) (n+k) :=
  (ShortComplex.homologyMap (productShort X n z hz A k)).hom

theorem productHomology_natural {A B : TopCat.{0}} (f : A ⟶ B) (k : ℕ) (x : Homology A k) :
    productHomology X n z hz B k (inducedQ f k x) =
      inducedQ ((appendSpace X).map f) (n+k) (productHomology X n z hz A k x) := by
  let L := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ)
    (ComplexShape.down ℕ) k).map (chainQ f)
  let R := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ)
    (ComplexShape.down ℕ) (n+k)).map (chainQ ((appendSpace X).map f))
  have e : (L ≫ productShort X n z hz B k).τ₂ = (productShort X n z hz A k ≫ R).τ₂ := by
    change L.τ₂ ≫ (productShort X n z hz B k).τ₂ = (productShort X n z hz A k).τ₂ ≫ R.τ₂
    erw [productShort_middle,productShort_middle]
    exact fixedCycleProductChosen_natural X n z hz A B f k
  exact middle_square L (productShort X n z hz B k) (productShort X n z hz A k) R e x

theorem productHomology_representative (A : TopCat.{0}) (k : ℕ)
    (x : ((ratChains A).sc k).cycles) :
    let S := (ratChains A).sc k
    let T := (ratChains (TopCat.of (A × X))).sc (n+k)
    ∃ y : T.cycles,
      T.iCycles y = fixedCycleProductChosen X n z hz A k (S.iCycles x) ∧
      T.homologyπ y = productHomology X n z hz A k (S.homologyπ x) := by
  intro S T
  let f := productShort X n z hz A k
  refine ⟨ShortComplex.cyclesMap f x,?_,?_⟩
  · have h : T.iCycles (ShortComplex.cyclesMap f x) = f.τ₂ (S.iCycles x) :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ShortComplex.cyclesMap_i f)) x
    exact h.trans (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (productShort_middle X n z hz A k)) (S.iCycles x))
  · exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (ShortComplex.homologyπ_naturality f)) x).symm

end KingWalterExperiment
