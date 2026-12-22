import KroneckerWeistLocalizationBasic
import KroneckerRWEulerOpen

/-! The active word classes are finite, including when the source has
dimension zero. Changing representatives preserves compatibility and the
homeomorphism type of the induced stable quotient. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WeistLocalization
open KroneckerPublishedModuli TorusLocalization KroneckerApplicationScope
open KroneckerWeistStableIndexEquivalence KroneckerManuscriptCoverParameters
open KroneckerFiniteSupportInducedQuiver KroneckerAbelianCover
attribute [local instance] Classical.decEq Classical.propDecidable

local notation "K₃" => KroneckerWeistApplicationGates.base

theorem compatible_class {B : Datum} {d e : (wordCover B).V →₀ ℕ}
    (h : Quotient.mk (translationSetoid B) d = Quotient.mk _ e)
    (hd : Compatible B d) : Compatible B e := by
  obtain ⟨g,hg⟩ := Quotient.exact h
  rw [← hg]
  intro v
  rw [shifted, ← Finsupp.mapDomain_comp]
  exact hd v

def classEquiv {a b : ℕ} {d e : (wordCover (K₃ a b)).V →₀ ℕ}
    (h : Quotient.mk (translationSetoid (K₃ a b)) d = Quotient.mk _ e) :
    canonical (coverDatum (K₃ a b) d) ≃ₜ canonical (coverDatum (K₃ a b) e) :=
  KroneckerWeistClassTopology.classHomeomorph a b (d := d) (e := e) h

theorem value_mk {a b : ℕ} (d : (wordCover (K₃ a b)).V →₀ ℕ)
    (q : Active (K₃ a b)) (he : Quotient.mk (translationSetoid (K₃ a b)) d = q.val) :
    value q = chi (coverDatum (K₃ a b) d) :=
  chi_eq (classEquiv ((Quotient.out_eq q.val).trans he.symm))

/-- The finite source index on the connected model applies to positive
source total. The chosen representative of each active class supplies
the stable representation needed for that index. -/
private def toSource (a b : ℕ) (ha : 0 < a) (q : Active (K₃ a b)) : SourceIndex a b := by
  let d := q.val.out
  have hd : d.mapDomain Prod.fst = pairDimension a b :=
    (KroneckerWeistApplicationGates.compatible_dictionary a b d).mp q.property.1
  have hs : Nonempty (KroneckerWeistOrbitTopology.coverSpace d a b) := q.property.2
  refine ⟨q.val,?_⟩
  obtain ⟨R,hR⟩ := (KroneckerCanonicalSupportOrbit.nonempty_iff
    KroneckerWeistCoverEmbedding.cover d (fun v => negativeWeight a b v.1)).mp hs
  exact ⟨⟨d,R⟩, KroneckerWeistApplicationGates.compatible_nonzero a b ha d hd,
    hd,hR,Quotient.out_eq q.val⟩

/-- If the source total is zero, the induced quiver has no arrows. -/
private theorem noArrow (b : ℕ) (d : (wordCover (K₃ 0 b)).V →₀ ℕ)
    (hd : Compatible (K₃ 0 b) d) (e : (coverDatum (K₃ 0 b) d).A) : False := by
  let x := (wordCover (K₃ 0 b)).source e.val
  have hp : d x ≠ 0 := Finsupp.mem_support_iff.mp e.property.1
  have hle : Finsupp.single x (d x) ≤ d := by
    intro y
    by_cases h : x = y
    · subst y
      simp
    · rw [Finsupp.single_apply, ite_eq_right (Ne.symm h)]
      exact Nat.zero_le _
  have hi := (Finsupp.mapDomain_mono (f := Prod.fst) hle) x.1
  rw [Finsupp.mapDomain_single, Finsupp.single_eq_same, hd x.1] at hi
  exact hp (Nat.eq_zero_of_le_zero hi)

/-- Stability now places all occupied vertices at one word. The empty
support is included in the assertion. -/
private theorem oneWord (b : ℕ) (q : Active (K₃ 0 b)) :
    ∃ g : FreeGroup (K₃ 0 b).A, ∀ v ∈ q.val.out.support, v.2 = g := by
  let d := q.val.out
  by_cases hz : d = 0
  · refine ⟨1,?_⟩
    change ∀ v ∈ d.support, v.2 = 1
    simp [hz]
  obtain ⟨u,hu⟩ := Finsupp.support_nonempty_iff.mpr hz
  let Q := supportQuiver (wordCover (K₃ 0 b)) d
  let : Fintype Q.V := inferInstanceAs (Fintype (SupportVertex d))
  let : Fintype Q.A := (coverDatum (K₃ 0 b) d).arrows
  let θ := (coverDatum (K₃ 0 b) d).weight
  obtain ⟨R,hR⟩ := (KroneckerCanonicalStableOrbit.space_nonempty_iff
    Q.source Q.target (supportDimension d) θ).mp q.property.2
  have same (x y : Q.V) : x = y := by
    obtain ⟨p⟩ := KroneckerStableSupportTypedConnectivity.finite_stable_walk_connected
      Q (supportDimension d) R θ hR
      (fun z => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp z.property)) x y
    cases p with
    | nil => rfl
    | forward e _ => exact (noArrow b d q.property.1 e).elim
    | backward e _ => exact (noArrow b d q.property.1 e).elim
  exact ⟨u.2, fun v hv => congrArg (fun z : Q.V => z.val.2) (same ⟨v,hv⟩ ⟨u,hu⟩)⟩

private theorem sourceZero (b : ℕ) : Subsingleton (Active (K₃ 0 b)) := by
  let B := K₃ 0 b
  let f : B.V → (wordCover B).V := fun v => (v,1)
  have fixed (q : Active B) :
      q.val = Quotient.mk (translationSetoid B) ((pairDimension 0 b).mapDomain f) := by
    obtain ⟨g,hg⟩ := oneWord b q
    have hd := (KroneckerWeistApplicationGates.compatible_dictionary 0 b _).mp q.property.1
    refine (Quotient.out_eq q.val).symm.trans (Quotient.sound ⟨g⁻¹,?_⟩)
    rw [← hd, ← Finsupp.mapDomain_comp, shifted]
    apply Finsupp.mapDomain_congr rfl
    intro v hv
    exact Prod.ext rfl (show g⁻¹ * v.2 = 1 by rw [hg _ hv,inv_mul_cancel])
  exact ⟨fun q r => Subtype.ext ((fixed q).trans (fixed r).symm)⟩

instance activeFinite (a b : ℕ) : Finite (Active (K₃ a b)) := by
  by_cases ha : 0 < a
  · let := sourceIndex_finite a b ha
    apply Finite.of_injective (toSource a b ha)
    intro q r h
    have he := congrArg Subtype.val h
    exact Subtype.ext he
  · have hz : a = 0 := by omega
    subst a
    let := sourceZero b
    infer_instance

/-- Rewrite the finite active sum as the full finsum for any section
of the translation quotient. A compatible omitted class contributes
zero by the empty-space Euler calculation. -/
theorem toScoped (G : KroneckerScopedModuli.Geometry) (a b : ℕ)
    [Fintype (Active (K₃ a b))]
    (h : chi (K₃ a b) = ∑ q : Active (K₃ a b), value q)
    (rep : Class (K₃ a b) → (wordCover (K₃ a b)).V →₀ ℕ)
    (hr : ∀ q, Quotient.mk (translationSetoid (K₃ a b)) (rep q) = q) :
    G.euler (K₃ a b) = ∑ᶠ q, KroneckerScopedModuli.localizationTerm G a b (rep q) := by
  let t := fun q => KroneckerScopedModuli.localizationTerm G a b (rep q)
  let s := Finset.univ.image (fun q : Active (K₃ a b) => q.val)
  have hs : Function.support t ⊆ (s : Set (Class (K₃ a b))) := by
    intro q hq
    by_contra hn
    apply hq
    unfold t KroneckerScopedModuli.localizationTerm
    split_ifs with hc
    · let := coverCovered a b (rep q) hc
      let : IsEmpty (canonical (coverDatum (K₃ a b) (rep q))) := by
        apply not_nonempty_iff.mp
        intro hx
        have he := (hr q).trans (Quotient.out_eq q).symm
        let i : Active (K₃ a b) := ⟨q,compatible_class he hc,hx.map (classEquiv he)⟩
        exact hn (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      rw [← G.euler_comparison]
      exact HasEuler.unique (X := canonical (coverDatum (K₃ a b) (rep q)))
        ⟨G.canonicalAdmissible _,rfl⟩ HasEuler.empty
    · rfl
  change G.euler (K₃ a b) = ∑ᶠ q, t q
  rw [← G.euler_comparison, finsum_eq_sum_of_support_subset _ hs]
  refine h.trans ?_
  unfold s
  rw [Finset.sum_image (by intro x _ y _ he; exact Subtype.ext he)]
  apply Finset.sum_congr rfl
  intro q _
  have hc := compatible_class ((Quotient.out_eq q.val).trans (hr q.val).symm) q.property.1
  let := coverCovered a b (rep q.val) hc
  unfold t KroneckerScopedModuli.localizationTerm
  rw [dite_eq_left hc]
  exact (value_mk (rep q.val) q (hr q.val)).trans (G.euler_comparison _)

end WeistLocalization
