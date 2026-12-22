import KroneckerBLMMREulerAdaptedConvex

/-!
# Convex charts cut by a coordinate axis

Restrict an embedding to a patch in its range. Applying the same
construction to the two complementary strata identifies their parts
of the chart with the zero section and its complement.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags

theorem embedding_patch {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {e : Y → X} (he : Topology.IsEmbedding e) (O : Set X) (hs : O ⊆ Set.range e) :
    Nonempty (O ≃ₜ (e ⁻¹' O : Set Y)) := by
  have h : e '' (e ⁻¹' O) = O := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      obtain ⟨y,rfl⟩ := hs hx
      exact ⟨y,hx,rfl⟩
  exact ⟨(Homeomorph.setCongr h.symm).trans (he.homeomorphImage (e ⁻¹' O)).symm⟩

private theorem embedding_stratum {X Y A : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A]
    {e : Y → X} {a : A → X} {O : Set X} {p : Y → Prop}
    (he : Topology.IsEmbedding e) (ha : Topology.IsEmbedding a) (hs : O ⊆ Set.range e)
    (hp : ∀ y, e y ∈ Set.range a ↔ p y) :
    Nonempty ((a ⁻¹' O : Set A) ≃ₜ ({y : Y | y ∈ e ⁻¹' O ∧ p y} : Set Y)) := by
  have hi : a '' (a ⁻¹' O) = O ∩ Set.range a := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz,z,rfl⟩
    · rintro ⟨hx,z,rfl⟩
      exact ⟨z,hx,rfl⟩
  obtain ⟨d⟩ := embedding_patch he (O ∩ Set.range a) (by intro x hx; exact hs hx.1)
  have h : e ⁻¹' (O ∩ Set.range a) = {y : Y | y ∈ e ⁻¹' O ∧ p y} := by
    ext y
    exact and_congr Iff.rfl (hp y)
  exact ⟨((ha.homeomorphImage (a ⁻¹' O)).trans (Homeomorph.setCongr hi)).trans
    (d.trans (Homeomorph.setCongr h))⟩

private theorem stratum_image {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {d : Y → Z} (hd : Topology.IsEmbedding d) (W : Set Y) (p : Z → Prop) :
    Nonempty (({y : Y | y ∈ W ∧ p (d y)} : Set Y) ≃ₜ
      ({z : Z | z ∈ d '' W ∧ p z} : Set Z)) := by
  have h : d '' {y : Y | y ∈ W ∧ p (d y)} = {z : Z | z ∈ d '' W ∧ p z} := by
    ext z
    constructor
    · rintro ⟨y,⟨hy,hp⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,hp⟩
    · rintro ⟨⟨y,hy,rfl⟩,hp⟩
      exact ⟨y,⟨hy,hp⟩,rfl⟩
  exact ⟨(hd.homeomorphImage _).trans (Homeomorph.setCongr h)⟩

theorem axis_chart_on {X A V : Type}
    [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace V]
    {a : A → X} {v : V → X} {r n : ℕ}
    {U : Set ((Fin r → ℂ) × (Fin n → ℂ))} (hu : IsOpen U) (e : U → X)
    (he : Topology.IsOpenEmbedding e) (ha : Topology.IsEmbedding a)
    (hv : Topology.IsEmbedding v) (hc : Set.range a = (Set.range v)ᶜ)
    (hz : ∀ p, e p ∈ Set.range a ↔ p.val.2 = 0) {O : Set X}
    (ho : IsOpen O) (hs : O ⊆ Set.range e)
    (hconv : Convex ℝ ((Subtype.val : U → _) '' (e ⁻¹' O))) :
    ConvexPatch a v O := by
  have hn (p : U) : e p ∈ Set.range v ↔ p.val.2 ≠ 0 := by
    constructor
    · intro h h0
      have hm := (hz p).mpr h0
      rw [hc] at hm
      exact hm h
    · intro h
      by_contra hm
      apply h
      apply (hz p).mp
      rw [hc]
      exact hm
  let W := e ⁻¹' O
  have hw : IsOpen W := ho.preimage he.continuous
  have hd := hu.isOpenEmbedding_subtypeVal.isEmbedding
  obtain ⟨b⟩ := embedding_patch he.isEmbedding O hs
  obtain ⟨ba⟩ := embedding_stratum he.isEmbedding ha hs hz
  obtain ⟨bv⟩ := embedding_stratum he.isEmbedding hv hs hn
  obtain ⟨da⟩ := stratum_image hd W (fun p => p.2 = 0)
  obtain ⟨dv⟩ := stratum_image hd W (fun p => p.2 ≠ 0)
  exact ⟨r, n, Subtype.val '' W, hu.isOpenMap_subtypeVal _ hw, hconv,
    ⟨b.trans (hd.homeomorphImage W)⟩, ⟨ba.trans da⟩, ⟨bv.trans dv⟩⟩

end BLMMRPrimitive.Flags
end
