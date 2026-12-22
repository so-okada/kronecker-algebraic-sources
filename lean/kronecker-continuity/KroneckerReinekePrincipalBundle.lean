import KroneckerReinekeProjectiveGauge

/-! Equivariant local products over every stable orbit presentation.

Compare Reineke (2008), Proposition 3.5 and §3.5, for the principal
fibration of the stable locus. Here `Principal` expresses local
triviality by equivariant homeomorphisms for the effective group.
The construction uses continuous local sections of an orbit projection. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Reineke.Bundle
open Topology KroneckerPublishedModuli KingWalterExperiment
open KroneckerCanonicalStableOrbit

variable {D : Datum} {Y : TopCat.{0}} (P : Presentation D Y)

theorem invariant (k : PG D) (M : Representatives D) :
    P.project (act D k M) = P.project M := by
  obtain ⟨g,rfl⟩ := onto D k
  rw [act_proj]
  exact ((P.fibers M _).mpr ⟨g,rfl⟩).symm

abbrev Tube (U : Set Y) := ↥(P.project ⁻¹' U)

def base {U : Set Y} (x : Tube P U) : U := ⟨P.project x.val,x.property⟩

theorem continuous_base (U : Set Y) : Continuous (base P (U := U)) :=
  (P.quotient.continuous.comp continuous_subtypeVal).subtype_mk _

variable {U : Set Y} (s : U → Representatives D) (hs : ∀ u, P.project (s u) = u.val)

include hs in
theorem over_base (x : Tube P U) :
    P.project (s (base P x)) = P.project x.val := hs _

def pairAt (x : Tube P U) : Matched D :=
  ⟨(s (base P x),x.val), (P.fibers _ _).mp (over_base P s hs x)⟩

def assemble (z : U × PG D) : Tube P U :=
  ⟨act D z.2 (s z.1), by
    change P.project (act D z.2 (s z.1)) ∈ U
    rw [invariant, hs]
    exact z.1.property⟩

theorem assemble_base (z : U × PG D) : base P (assemble P s hs z) = z.1 :=
  Subtype.ext ((invariant P z.2 (s z.1)).trans (hs z.1))

/-- Left translation on the second coordinate realizes change of basis. -/
def chart (hz : Nonzero D) (hc : Continuous s) : U × PG D ≃ₜ Tube P U where
  toFun := assemble P s hs
  invFun x := (base P x, division D (pairAt P s hs x))
  left_inv z := by
    apply Prod.ext
    · exact assemble_base P s hs z
    · apply free D hz (s z.1)
      change act D (division D (pairAt P s hs (assemble P s hs z))) (s z.1) =
        act D z.2 (s z.1)
      have h := division_spec D (pairAt P s hs (assemble P s hs z))
      change act D (division D (pairAt P s hs (assemble P s hs z)))
        (s (base P (assemble P s hs z))) = act D z.2 (s z.1) at h
      rwa [assemble_base] at h
  right_inv x := Subtype.ext (division_spec D (pairAt P s hs x))
  continuous_toFun := ((continuous_act D).comp
    (continuous_snd.prodMk (hc.comp continuous_fst))).subtype_mk _
  continuous_invFun := (continuous_base P U).prodMk ((continuous_division D hz).comp
    (((hc.comp (continuous_base P U)).prodMk continuous_subtypeVal).subtype_mk _))

/-- The action is the left action of the actual projective gauge group.
The product homeomorphisms are over the base and equivariant. -/
def Principal (D : Datum) {Y : TopCat.{0}} (p : Representatives D → Y) : Prop :=
  IsOpenQuotientMap p ∧ Continuous (fun z : PG D × Representatives D => act D z.1 z.2) ∧
    (∀ M, act D 1 M = M) ∧ (∀ g h M, act D (g*h) M = act D g (act D h M)) ∧
    (∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
      ∃ e : (U × PG D) ≃ₜ ↥(p ⁻¹' U),
        (∀ u g, p (e (u,g)).val = u.val) ∧
        ∀ u g h, (e (u,g*h)).val = act D g (e (u,h)).val)

theorem principal (hz : Nonzero D) : Principal D P.project := by
  refine ⟨⟨P.quotient.surjective,P.quotient.continuous,Reineke.presentation_open D P⟩,
    continuous_act D, act_one D, act_mul D, ?_⟩
  intro y
  obtain ⟨U,ho,hy,s,hc,hs⟩ := local_representative D hz P y
  exact ⟨U,ho,hy,chart P s hs hz hc,
    fun u g => (invariant P g (s u)).trans (hs u),
    fun u g h => act_mul D g h (s u)⟩

/-- All finite quivers, nonzero dimension vector, arbitrary integral weight. -/
theorem canonical_principal (D : Datum) (hz : Nonzero D) :
    Principal D (Y := canonical D) (project D.source D.target D.dimension D.weight) := by
  let P : Presentation D (canonical D) :=
    ⟨project D.source D.target D.dimension D.weight,
      isQuotientMap_quotient_mk', project_eq_iff _ _ _ _⟩
  exact principal P hz

end Reineke.Bundle
