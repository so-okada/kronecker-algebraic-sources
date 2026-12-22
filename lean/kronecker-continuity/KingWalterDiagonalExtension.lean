import KingWalterDiagonalContraction

/-!
One-sided extension of the diagonal suffices. The square need not have a
Künneth decomposition. The operations, base change, and diagonal identities
in this argument are hypotheses on the actual rational duals.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace KingWalterExperiment
open CategoryTheory KroneckerOrdinarySingularEuler

def mixedSpace (B X : TopCat.{0}) := TopCat.of (B × X)

variable {X B : TopCat.{0}} (j : X ⟶ B)

def mixedSecond (B X : TopCat.{0}) : mixedSpace B X ⟶ X :=
  TopCat.ofHom ⟨Prod.snd,continuous_snd⟩

def mixedMap : squareSpace X ⟶ mixedSpace B X :=
  TopCat.ofHom ⟨fun x => (j x.1,x.2),(j.hom.continuous.comp continuous_fst).prodMk continuous_snd⟩

theorem mixed_second_pull (a : TotalDual X) :
    pullDual (mixedMap j) (pullDual (mixedSecond B X) a) = pullDual (secondMap X) a :=
  (pullDual_comp (mixedMap j) (mixedSecond B X) a).symm

variable (u : DualProduct X) (m : DualProduct (squareSpace X)) (v : DualProduct (mixedSpace B X))
  (push : TotalDual (squareSpace X) →ₗ[ℚ] TotalDual X)
  (integrate : TotalDual (mixedSpace B X) →ₗ[ℚ] TotalDual B)

theorem diagonal_lifts
    (hmul : ∀ z a, pullDual (mixedMap j) (v z (pullDual (mixedSecond B X) a)) =
      m (pullDual (mixedMap j) z) (pullDual (mixedMap j) (pullDual (mixedSecond B X) a)))
    (hbase : ∀ z, pullDual j (integrate z) = push (pullDual (mixedMap j) z))
    (δ : TotalDual (squareSpace X))
    (hdiag : ∀ a, m δ (pullDual (firstMap X) a) = m δ (pullDual (secondMap X) a))
    (hproj : ∀ z a, push (m z (pullDual (firstMap X) a)) = u (push z) a)
    (hnorm : ∀ a, u (push δ) a = a)
    (w : TotalDual (mixedSpace B X)) (hw : pullDual (mixedMap j) w = δ)
    (a : TotalDual X) :
    pullDual j (integrate (v w (pullDual (mixedSecond B X) a))) = a := by
  rw [hbase,hmul,mixed_second_pull,hw,← hdiag,hproj,hnorm]

theorem odd_vanishing_of_extension (hX : Admissible X) (hB : evenDual B = ⊤)
    (hmul : ∀ z a, pullDual (mixedMap j) (v z (pullDual (mixedSecond B X) a)) =
      m (pullDual (mixedMap j) z) (pullDual (mixedMap j) (pullDual (mixedSecond B X) a)))
    (hbase : ∀ z, pullDual j (integrate z) = push (pullDual (mixedMap j) z))
    (δ : TotalDual (squareSpace X))
    (hdiag : ∀ a, m δ (pullDual (firstMap X) a) = m δ (pullDual (secondMap X) a))
    (hproj : ∀ z a, push (m z (pullDual (firstMap X) a)) = u (push z) a)
    (hnorm : ∀ a, u (push δ) a = a)
    (he : δ ∈ LinearMap.range (pullDual (mixedMap j))) :
    ∀ n, Odd n → betti X n = 0 := by
  obtain ⟨w,hw⟩ := he
  apply (evenDual_iff X hX).mp
  apply top_unique
  intro a _
  rw [← diagonal_lifts j u m v push integrate hmul hbase δ hdiag hproj hnorm w hw a]
  exact pullDual_even j (by rw [hB]; exact Submodule.mem_top)

end KingWalterExperiment
