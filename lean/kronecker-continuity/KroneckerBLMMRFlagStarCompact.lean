import KroneckerBLMMRFlagStarRecover
import KroneckerBLMMRFlagStarRotate
import KroneckerBLMMRFlagStarStable
import KroneckerBLMMRFlagWeakCompact
import KroneckerBLMMRFlagRegular
import KroneckerBLMMRFlagFactors
import KroneckerBLMMRFlagOpen

/-!
# Compactness for regular flag weights

Restrict a compact set of weak representatives to the closed incidence
conditions on the legs. Recovery, followed by absence of proper ties,
makes extraction land in the stable locus. Ordered QR supplies a point
in this compact set above each filtered orbit.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace BLMMRPrimitive.Flags
open KingWalterExperiment

variable {L R S T : Finset Label} {w : Label → ℚ} {x c : ℚ}

theorem compact_filtered (m : ℕ) (θ : Parameter) (hr : R.Nonempty)
    (he : θ.steps = R) (hp : ∀ i ∈ θ.steps, 0 < θ.coeff i)
    (hb : θ.wt (⊤ : Spaces R) = 0)
    (hn : ∀ U : Spaces R, U ≠ ⊥ → U ≠ ⊤ → θ.wt U ≠ 0) :
    CompactSpace (orbit {A : Blocks m R R | θ.Stable A}) := by
  let D := star m θ R
  obtain ⟨u,hu⟩ := test_dim_one he hr
  obtain ⟨K,hK,hw,hm⟩ := compact_weak_representatives D (star_acyclic m θ R)
    (star_balanced m hb) u hu
  let C : Set (StarFamily m θ R) := K ∩ {M : StarFamily m θ R | Aligned M}
  have hc : IsCompact C := hK.inter_right (isClosed_aligned (m := m) (θ := θ) (R := R))
  let V := {A : Blocks m R R | θ.Stable A}
  have hs (M : C) : θ.Stable (extract M.val) := by
    refine ⟨hb, ?_⟩
    intro U hi h₀ h₁
    exact lt_of_le_of_ne (aligned_weak (M := M.val) M.property.2 (hw _ M.property.1) U hi)
      (hn U h₀ h₁)
  let f : C → V := fun M => ⟨extract M.val,hs M⟩
  have hf : Continuous f := (continuous_extract.comp continuous_subtypeVal).subtype_mk _
  let q := Quotient.mk (orbitRel V)
  have hq : Continuous q := continuous_quotient_mk'
  have hsur : Function.Surjective (q ∘ f) := by
    intro y
    obtain ⟨A,rfl⟩ := Quotient.mk_surjective y
    obtain ⟨g,hg⟩ := hm (testFamily θ A.val) (stable_testFamily hp A.property)
    obtain ⟨Q,hQ,ha,hi⟩ := aligned_rotation (θ := θ) A.val g
    let N := rotate D Q (basisAction D g (testFamily θ A.val))
    refine ⟨⟨N,hg Q hQ,ha⟩, Eq.symm (Quotient.sound ?_)⟩
    exact hi
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc
  exact hsur.compactSpace (hq.comp hf)

theorem regular_compact (m : ℕ) (hw : Decreasing L w) (hg : Generic L w)
    (hx : x ∉ times L w) (hr : R ∈ family L) :
    CompactSpace (orbit (locus m w x R)) := by
  obtain ⟨θ,he,hp,hb,hn,hθ⟩ := regular_parameter hw hg hx hr
  have h : locus m w x R = {A : Blocks m R R | θ.Stable A} :=
    Set.ext fun A => (hθ m A).symm
  rw [h]
  exact compact_filtered m θ (mem_family.mp hr).2 he hp hb hn

theorem wall_compact (m : ℕ) (hw : Decreasing L w) (hg : Generic L w)
    (ht : Tied L w c S T) (hr : rate T < rate S) :
    CompactSpace (orbit (locus m w c S)) ∧ CompactSpace (orbit (locus m w c T)) ∧
    CompactSpace (orbit (side m w c (S ∪ T) S)) ∧
    CompactSpace (orbit (side m w c (S ∪ T) T)) := by
  obtain ⟨x,y,hxc,hcy,hx,hy,h₁,h₂⟩ := regular_neighbors L w c
  have hst : S ∪ T ∈ family L := by
    obtain ⟨hs, hne⟩ := mem_family.mp ht.1
    exact mem_family.mpr ⟨Finset.union_subset hs (mem_family.mp ht.2.1).1,
      hne.mono Finset.subset_union_left⟩
  obtain ⟨ha,hb⟩ := factor_loci m hg hx hxc h₁ ht
  obtain ⟨he,hf⟩ := adjacent_loci m hg hx hy hxc hcy h₁ h₂ ht hr
  rw [← ha,← hb,← he,← hf]
  exact ⟨regular_compact m hw hg hx ht.1,regular_compact m hw hg hx ht.2.1,
    regular_compact m hw hg hy hst,regular_compact m hw hg hx hst⟩

end BLMMRPrimitive.Flags
