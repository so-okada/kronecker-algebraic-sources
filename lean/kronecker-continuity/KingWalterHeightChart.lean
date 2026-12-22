import KingWalterLocalVariation
import KingWalterHeight

/-! Graph maps into the two open sides. Their common value on
the overlap sends a boundary to the punctured section in local coordinates. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

variable {X Z : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set X) (v : C(U,E)) (w : C(X,ℝ)) (hw : ∀ p : U, v p = 0 → w p.val = 1)

def sideGraph (hw : ∀ p : U, v p = 0 → w p.val = 1) (a : ℝ) (ha : a ≠ 0) :
    TopCat.of U ⟶ TopCat.of (localSide U E a) := by
  have hn (p : U) : v p ≠ 0 ∨ a * w p.val ≠ 0 := by
    by_cases he : v p = 0
    · exact Or.inr (by rw [hw p he,mul_one]; exact ha)
    · exact Or.inl he
  have hp (p : U) : v p ≠ 0 ∨ 0 < a * (a * w p.val) := by
    by_cases he : v p = 0
    · exact Or.inr (by rw [hw p he,mul_one]; exact mul_self_pos.mpr ha)
    · exact Or.inl he
  let f := fun p : U => (⟨(v p,a * w p.val),hn p⟩ : suspendedFiber E)
  have hf : Continuous f :=
    (v.continuous.prodMk (continuous_const.mul (w.continuous.comp continuous_subtypeVal))).subtype_mk _
  exact TopCat.ofHom ⟨fun p => ⟨(p,f p),hp p⟩,(continuous_id.prodMk hf).subtype_mk _⟩

theorem graph_variation [ContractibleSpace U] (V : Set X)
    (ho : IsOpen U) (hp : IsOpen V) (hc : ∀ x : X, x ∈ U ∨ x ∈ V)
    (hv : ∀ x ∈ V, w x = 0)
    (k : TopCat.of (U ∩ V : Set X) ⟶ TopCat.of (nonzeroVectors E))
    (hk : ∀ x, (k x).val = v (overlapLeft X U V x))
    (f g : X ⟶ Z) (m : TopCat.of (U × suspendedFiber E) ⟶ Z)
    (hf : inclusionQ X U ≫ f = sideGraph U v w hw 1 one_ne_zero ≫
      inclusionQ _ (localSide U E 1) ≫ m)
    (hg : inclusionQ X U ≫ g = sideGraph U v w hw (-1) (neg_ne_zero.mpr one_ne_zero) ≫
      inclusionQ _ (localSide U E (-1)) ≫ m)
    (he : inclusionQ X V ≫ f = inclusionQ X V ≫ g)
    (p : U) (n : ℕ) (d : Dual ℚ (Homology Z (n+1)))
    (hn : d.comp (inducedQ (atFiber (TopCat.of U) (suspendedFiber E) p ≫ m) (n+1)) ≠ 0) :
    ∃ ν : Dual ℚ (Homology (TopCat.of (nonzeroVectors E)) n), ν ≠ 0 ∧
      ∀ z, d (inducedQ f (n+1) z) - d (inducedQ g (n+1) z) =
        ν (inducedQ k n (mvBoundary X U V ho hp hc n z)) := by
  let I := TopCat.of (U ∩ V : Set X)
  let q := overlapLeft X U V
  let a : I ⟶ TopCat.of (localBand U E) := TopCat.ofHom
    ⟨fun x => ⟨(q x,(equatorMap E (k x)).val),(equatorMap E (k x)).property⟩,
    (q.hom.continuous.prodMk (continuous_subtypeVal.comp
      ((equatorMap E).hom.continuous.comp k.hom.continuous))).subtype_mk _⟩
  let b := sideGraph U v w hw 1 one_ne_zero
  let c := sideGraph U v w hw (-1) (neg_ne_zero.mpr one_ne_zero)
  have hl : a ≫ overlapLeft _ (localSide U E 1) (localSide U E (-1)) = q ≫ b := by
    apply TopCat.ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change ((k x).val, (0 : ℝ)) = (v (overlapLeft X U V x),1 * w x.val)
    rw [hk,hv _ x.property.2,mul_zero]
  have hr : a ≫ overlapRight _ (localSide U E 1) (localSide U E (-1)) = q ≫ c := by
    apply TopCat.ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change ((k x).val, (0 : ℝ)) = (v (overlapLeft X U V x),-1 * w x.val)
    rw [hk,hv _ x.property.2,mul_zero]
  let μ := d.comp (inducedQ (atFiber (TopCat.of U) (suspendedFiber E) p ≫ m) (n+1))
  obtain ⟨ν,hν,hne⟩ := transgress_suspension E n μ
  exact ⟨ν,hne hn,fun z => local_variation f g m a b c hl hr hf hg he ho hp hc p n d
    μ (fun _ => rfl) ν hν z⟩

end KingWalterExperiment
