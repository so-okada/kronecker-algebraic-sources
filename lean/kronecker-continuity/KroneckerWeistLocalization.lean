import KroneckerWeistLocalizationTerminal

/-! Iterated localization on induced support quivers. Start with weight
zero to remove unoccupied vertices. Subsequently use one arrow at a time. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WeistLocalization
open KroneckerPublishedModuli TorusLocalization
attribute [local instance] Classical.decEq Classical.propDecidable

local notation "K₃" => KroneckerWeistApplicationGates.base

theorem positive_support {a b : ℕ} [Fintype (Active (K₃ a b))] (hB : Nonzero (K₃ a b))
    (D : Datum) (P : Painting (K₃ a b) D) (hP : P.Valid)
    (hu : ∀ q, Subsingleton (Lift P q)) (ha : Acyclic D) (hb : Balanced D) (hz : Nonzero D)
    (hp : ∀ x, 0 < D.dimension x) : Formula P := by
  by_cases hc : Connected D
  · by_cases hi : ∀ a : D.A, Exact D (fun e => if e = a then 1 else 0)
    · obtain ⟨n,hn⟩ := integrable_of_indicators D hi P.color
      exact terminal P hP hp hc n hn
    · obtain ⟨e,he⟩ := not_forall.mp hi
      let w : D.A → ℤ := fun f => if f = e then 1 else 0
      refine step P hB hu ha hb hz w ?_
      intro i
      have hlt := decreases D hp w he i
      exact positive_support hB (child D w i) (P.up w i) (hP.up w i)
        (fun q => lift_subsingleton P w q (hu q) i)
        (child_acyclic D ha w i) (child_balanced D hb w i)
        (child_nonzero D w i) (child_positive D w i)
  · exact disconnected P hp hc
termination_by measure D
decreasing_by exact hlt

def root (B : Datum) : Painting B B := ⟨id,id⟩

theorem root_valid (B : Datum) : (root B).Valid :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ _ h => congrArg Prod.snd h,
    fun _ _ h => congrArg Prod.snd h,fun _ => rfl,Finsupp.mapDomain_id⟩

theorem root_lift {B : Datum} (q : Active B) : Nonempty (Lift (root B) q) := by
  refine ⟨⟨fun x => x.val.1,fun e => e.val.1,fun _ => rfl,fun _ => rfl,
    fun _ => rfl,fun _ => rfl,?_⟩⟩
  exact (KroneckerSupportDimensionPushforward.vector_push q.val.out Prod.fst).trans
    (Finsupp.ext q.property.1)

theorem root_unique {B : Datum} (q : Active B) : Subsingleton (Lift (root B) q) :=
  ⟨fun f g => Lift.ext (funext fun x => (f.side x).trans (g.side x).symm)
    (funext fun e => (f.color e).trans (g.color e).symm)⟩

theorem canonical_localization (a b : ℕ) [Fintype (Active (K₃ a b))]
    (ha : Acyclic (K₃ a b)) (hz : Nonzero (K₃ a b)) (hb : Balanced (K₃ a b)) :
    chi (K₃ a b) = ∑ q : Active (K₃ a b), value q := by
  let D := K₃ a b
  let w : D.A → ℤ := fun _ => 0
  have hf : Formula (root D) := by
    refine step (root D) hz root_unique ha hb hz w ?_
    intro i
    exact positive_support hz (child D w i) ((root D).up w i) ((root_valid D).up w i)
      (fun q => lift_subsingleton (root D) w q (root_unique q) i)
      (child_acyclic D ha w i) (child_balanced D hb w i)
      (child_nonzero D w i) (child_positive D w i)
  exact Eq.trans hf (Finset.sum_congr rfl (fun q _ => ite_eq_left (root_lift q)))

end WeistLocalization

namespace KroneckerPublishedInputBoundary
open KroneckerScopedModuli WeistLocalization

/-- Weist, Corollary 3.16 (arXiv v2, Corollary 3.14), for three arrows and
arbitrary representatives. Either entry may vanish. The pair must be nonzero. -/
theorem weist_localization (G : Geometry) :
  ∀ a b : ℕ, Acyclic (KroneckerWeistApplicationGates.base a b) →
    Connected (KroneckerWeistApplicationGates.base a b) →
    Nonzero (KroneckerWeistApplicationGates.base a b) →
    Balanced (KroneckerWeistApplicationGates.base a b) →
    ∀ (rep : Class (KroneckerWeistApplicationGates.base a b) →
      (wordCover (KroneckerWeistApplicationGates.base a b)).V →₀ ℕ),
      (∀ q, Quotient.mk (translationSetoid (KroneckerWeistApplicationGates.base a b))
        (rep q) = q) →
      G.euler (KroneckerWeistApplicationGates.base a b) =
        ∑ᶠ q, localizationTerm G a b (rep q) := by
  intro a b ha _ hz hb rep hr
  let := Fintype.ofFinite (Active (KroneckerWeistApplicationGates.base a b))
  exact toScoped G a b (canonical_localization a b ha hz hb) rep hr

end KroneckerPublishedInputBoundary

namespace WeistLocalization
open KroneckerScopedModuli KroneckerWeistApplicationGates KroneckerCitedGeometry

/-- The formula for the canonical quotient and the section given by
Quotient.out. The sole numerical hypothesis excludes the zero vector. -/
theorem canonical_finsum (a b : ℕ) (h : 0 < a + b) :
    geometry.euler (base a b) =
      ∑ᶠ q : Class (base a b), localizationTerm geometry a b q.out := by
  have hz : Nonzero (base a b) := by
    intro he
    have ha : a = 0 := congrFun he (0 : Fin 2)
    have hb : b = 0 := congrFun he (1 : Fin 2)
    omega
  exact KroneckerPublishedInputBoundary.weist_localization geometry a b
    (base_acyclic a b) (base_connected a b) hz (base_balanced a b)
    Quotient.out Quotient.out_eq

end WeistLocalization

open Lean in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    if m == `KroneckerBLMMRCanonicalPrimitive || m == `KroneckerFiniteCoefficientIntegration ||
        m == `KroneckerPublishedInputBoundary then
      throwError "Disallowed production import {m}"
  let target := `KroneckerPublishedInputBoundary.weist_localization
  unless (env.find? target).any (fun c => match c with | .thmInfo _ => true | _ => false) do
    throwError "Expected a theorem for {target}"
  logInfo m!"Checked {env.header.moduleNames.size} transitive imports"
