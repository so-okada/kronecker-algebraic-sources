import KroneckerWeistLocalizationImage
import KroneckerWeistLocalizationIsoLift
import KroneckerWeistLocalizationClasses
import KroneckerWeistLocalizationSteps

/-! At a terminal support the word labels induce a full embedding. When
the support is disconnected, both sides of the recursion vanish. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WeistLocalization
open KroneckerPublishedModuli TorusLocalization
attribute [local instance] Classical.decEq Classical.propDecidable

variable {B D : Datum}

theorem connected_image (T : Datum) (hp : ∀ x, 0 < T.dimension x)
    (hne : Nonempty (canonical T)) (v : T.V → D.V) (a : T.A → D.A)
    (hs : ∀ e, D.source (a e) = v (T.source e))
    (ht : ∀ e, D.target (a e) = v (T.target e)) (hv : Function.Surjective v) :
    Connected D := by
  obtain ⟨R,hR⟩ := (KroneckerCanonicalStableOrbit.space_nonempty_iff T.source T.target
    T.dimension T.weight).mp hne
  intro u z
  obtain ⟨x,rfl⟩ := hv u
  obtain ⟨y,rfl⟩ := hv z
  obtain ⟨p⟩ := @KroneckerStableSupportTypedConnectivity.finite_stable_walk_connected
    (quiv T) T.vertices T.dimension R T.weight hR hp x y
  induction p with
  | nil => exact .refl
  | forward e _ ih => exact Relation.ReflTransGen.head ⟨a e,Or.inl ⟨hs e,ht e⟩⟩ ih
  | backward e _ ih => exact Relation.ReflTransGen.head ⟨a e,Or.inr ⟨ht e,hs e⟩⟩ ih

theorem Lift.connected {P : Painting B D} {q : Active B} (f : Lift P q)
    (hp : ∀ x, 0 < D.dimension x) : Connected D := by
  refine connected_image (top q)
    (fun x => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp x.property))
    q.property.2 f.v f.a f.source f.target ?_
  intro x
  have hx : x ∈ (dim D).support := Finsupp.mem_support_iff.mpr (hp x).ne'
  rw [← f.push] at hx
  obtain ⟨u,_,hu⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx)
  exact ⟨u,hu⟩

theorem disconnected [Fintype (Active B)] (P : Painting B D)
    (hp : ∀ x, 0 < D.dimension x) (hc : ¬Connected D) : Formula P := by
  have hz : chi D = 0 := chi_zero D (fun h =>
    hc (connected_image D hp h id id (fun _ => rfl) (fun _ => rfl) Function.surjective_id))
  refine hz.trans (Finset.sum_eq_zero ?_).symm
  intro q _
  exact ite_eq_right (fun h => hc ((Classical.choice h).connected hp))

local notation "K₃" => KroneckerWeistApplicationGates.base
variable {a b : ℕ}

theorem terminal [Fintype (Active (K₃ a b))] (P : Painting (K₃ a b) D)
    (hP : P.Valid) (hp : ∀ x, 0 < D.dimension x) (hc : Connected D)
    (n : D.V → FreeGroup (K₃ a b).A)
    (hn : ∀ e, n (D.target e) = n (D.source e) * FreeGroup.of (P.color e)) :
    Formula P := by
  let v := fun x => (P.side x,n x)
  let d := imageDim D (K₃ a b) v
  let r := Quotient.mk (translationSetoid (K₃ a b)) d
  have H := image_valid P hP hp hc n hn
  have hd : Compatible (K₃ a b) d := by
    intro x
    unfold d imageDim
    rw [← Finsupp.mapDomain_comp]
    exact DFunLike.congr_fun hP.push x
  have he : chi D = chi (coverDatum (K₃ a b) d) := chi_eq H.homeo
  unfold Formula
  by_cases h : Nonempty (canonical D)
  · have eq : Quotient.mk (translationSetoid (K₃ a b)) d =
        Quotient.mk (translationSetoid (K₃ a b)) r.out := (Quotient.out_eq r).symm
    let q : Active (K₃ a b) :=
      ⟨r,compatible_class eq hd,(h.map H.homeo).map (classEquiv eq)⟩
    have hq : Nonempty (Lift P q) := H.lift P (fun _ => rfl) (fun _ => rfl) q rfl
    rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ _)]
    · rw [contribution,ite_eq_left hq]
      exact he.trans (value_mk d q rfl).symm
    · intro j _ hj
      unfold contribution
      exact ite_eq_right (fun ⟨f⟩ => hj (Subtype.ext (image_unique P n hn j f).symm))
  · refine (chi_zero D h).trans (Finset.sum_eq_zero ?_).symm
    intro q _
    unfold contribution
    split_ifs with hq
    · exact (value_mk d q (image_unique P n hn q (Classical.choice hq))).trans
        (he.symm.trans (chi_zero D h))
    · rfl

end WeistLocalization
