import KroneckerReinekeExpansionArrows
/-! Identity arrows force a single invertible map at each old vertex.
The orbit reflection does not require a stability assumption. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
namespace Reineke.Expansion
open Module KroneckerPublishedModuli KroneckerFiniteQuiverHom KroneckerRingQuiverFamilies
open Reineke.Bipartite
attribute [local instance] Classical.decEq

variable (D : Datum) {M N : Fam D}
    (F : S D ≃ₗ[ℂ] S D) (G : T D ≃ₗ[ℂ] T D)
    (he : ∀ l x, G (arrows D M l x) = arrows D N l (F x))

def vertex (v : D.V) : Module.End ℂ (Vect D v) :=
  (proj D v (first D v)).comp (F.toLinearMap.comp (liftAt D v))

include he in
theorem link (v : D.V) (j : Fin (right D v)) (x : Vect D v) :
    G (incl D v j x) = incl D v j (vertex D F v x) := by
  have h := he (label D (.inl ⟨v,first D v,j⟩)) (liftAt D v x)
  rw [apply_pack,apply_pack] at h
  change G (incl D v j (proj D v (first D v) (liftAt D v x))) = _ at h
  rw [proj_lift] at h
  exact h

include he in
theorem vertex_inj (v : D.V) : Function.Injective (vertex D F v) := by
  intro x y hxy
  apply incl_inj D v (lastCopy D v)
  apply G.injective
  rw [link D F G he,link D F G he,hxy]

include he in
theorem intertwines (a : D.A) (x : Vect D (D.source a)) :
    vertex D F (D.target a) (arrow D M a x) = arrow D N a (vertex D F (D.source a) x) := by
  let i := first D (D.source a)
  let j := lastCopy D (D.target a)
  have h := he (label D (.inr ⟨a,i,j⟩)) (liftAt D (D.source a) x)
  rw [apply_pack,apply_pack] at h
  change G (incl D (D.target a) j (arrow D M a
    (proj D (D.source a) (first D (D.source a)) (liftAt D (D.source a) x)))) = _ at h
  rw [proj_lift,link D F G he] at h
  exact incl_inj D (D.target a) j h

theorem reflect_orbit (ho : ∃ g : GroupAt (target D),
    act (target D) g (pack D M) = pack D N) :
    ∃ g : GroupAt D, act D g M = N := by
  obtain ⟨e⟩ := (complex_orbit_iff_iso _ _ _ _ _).mp ho
  let f : S D ≃ₗ[ℂ] S D := e.map (0 : Fin 2)
  let g : T D ≃ₗ[ℂ] T D := e.map (1 : Fin 2)
  have eq : ∀ l x, g (arrows D M l x) = arrows D N l (f x) := e.commutes
  apply (complex_orbit_iff_iso _ _ _ _ _).mpr
  refine ⟨{
    map := fun v => LinearEquiv.ofBijective (vertex D f v)
      ⟨vertex_inj D f g eq v,LinearMap.injective_iff_surjective.mp (vertex_inj D f g eq v)⟩
    commutes := ?_ }⟩
  exact intertwines D f g eq

end Reineke.Expansion
