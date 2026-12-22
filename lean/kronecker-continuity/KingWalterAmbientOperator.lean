import KingWalterProjectedCore
import KingWalterIncidence

/-! Stabilize a morphism of two bundles in fixed ambient coordinates.
The target projection extends even when the morphism itself does not. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace KingWalterExperiment
open scoped Topology

variable {X Z V W H K ι κ : Type} [TopologicalSpace X] [TopologicalSpace Z]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]

def sumProjection (R : Z → H →ₗ[ℂ] H) (S : Z → K →ₗ[ℂ] K) (z : Z) :
    (K × H) →ₗ[ℂ] (K × H) :=
  (S z).prodMap (LinearMap.id - R z)

theorem sumProjection_family {R : Z → H →ₗ[ℂ] H} {S : Z → K →ₗ[ℂ] K}
    (hr : projectionFamily R) (hs : projectionFamily S) : projectionFamily (sumProjection R S) := by
  constructor
  · exact (hs.1.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      (continuous_snd.snd.sub (hr.1.comp (continuous_fst.prodMk continuous_snd.snd)))
  · intro z v
    apply Prod.ext
    · exact hs.2 _ _
    · change (v.2 - R z v.2) - R z (v.2 - R z v.2) = v.2 - R z v.2
      rw [map_sub,hr.2,sub_self,sub_zero]

def ambientOperator (j : X → V →ₗ[ℂ] H) (r : X → H →ₗ[ℂ] V)
    (k : X → W →ₗ[ℂ] K) (d : X → V →ₗ[ℂ] W) (x : X) : H →ₗ[ℂ] K × H :=
  ((k x).comp ((d x).comp (r x))).prod (LinearMap.id - (j x).comp (r x))

variable {A : VectorBundleCore ℂ X V ι} {B : VectorBundleCore ℂ X W κ}
  {q : X → Z} {R : Z → H →ₗ[ℂ] H} {S : Z → K →ₗ[ℂ] K}
  {j : X → V →ₗ[ℂ] H} {r : X → H →ₗ[ℂ] V}
  {k : X → W →ₗ[ℂ] K} {s : X → K →ₗ[ℂ] W}

theorem ambientOperator_continuous (ha : realizesCore q A R j r) (hb : realizesCore q B S k s)
    (d : X → V →ₗ[ℂ] W) (hd : Continuous fun u : A.TotalSpace => (⟨u.1,d u.1 u.2⟩ : B.TotalSpace)) :
    Continuous fun p : X × H => ambientOperator j r k d p.1 p.2 :=
  (hb.2.1.comp (hd.comp ha.2.2.1)).prodMk (continuous_snd.sub (ha.2.1.comp ha.2.2.1))

theorem ambientOperator_fixed (ha : realizesCore q A R j r) (hb : realizesCore q B S k s)
    (d : X → V →ₗ[ℂ] W) (x : X) (u : H) :
    sumProjection R S (q x) (ambientOperator j r k d x u) = ambientOperator j r k d x u := by
  obtain ⟨_,_,_,hj,hr⟩ := ha
  obtain ⟨_,_,_,hk,hs⟩ := hb
  apply Prod.ext
  · change S (q x) (k x (d x (r x u))) = k x (d x (r x u))
    rw [← hs,hk]
  · change (u - j x (r x u)) - R (q x) (u - j x (r x u)) = u - j x (r x u)
    rw [← hr,map_sub,hj,sub_self,map_zero,sub_zero]

theorem ambientOperator_zero_iff (ha : realizesCore q A R j r) (hb : realizesCore q B S k s)
    (d : X → V →ₗ[ℂ] W) (x : X) (u : H) :
    ambientOperator j r k d x u = 0 ↔
      stabilizedEvaluation (d x) (splitCoordinates (j x) (r x) (ha.2.2.2.1 x)) u = 0 := by
  have hk := hb.2.2.2.1
  constructor
  · intro h
    have he : k x (d x (r x u)) = 0 := congrArg Prod.fst h
    have hz := congrArg (s x) he
    rw [hk,map_zero] at hz
    exact Prod.ext hz (Subtype.ext (congrArg Prod.snd h))
  · intro h
    have he : d x (r x u) = 0 := congrArg Prod.fst h
    have hz : u - j x (r x u) = 0 := congrArg Subtype.val (congrArg Prod.snd h)
    exact Prod.ext ((congrArg (k x) he).trans (map_zero _)) hz

end KingWalterExperiment
