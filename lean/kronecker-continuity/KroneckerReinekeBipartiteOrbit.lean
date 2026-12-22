import KroneckerReinekeBipartiteStability

/-! Reflection of isomorphisms. The padded isomorphism may use the
full general linear groups. Its diagonal blocks suffice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Reineke.Bipartite
open Module KroneckerPublishedModuli KroneckerFiniteQuiverHom KroneckerRingQuiverFamilies
variable {m : ℕ}
open KroneckerReflectionPairModel
variable {s t : Dim m}

variable {M N : Fam (data s t)}

private theorem joint_kernel {r a b : ℕ} {A : PairRep r a b}
    (ha : 0 < a) (hb : 0 < b) (h : PairStable A)
    (z : Space a) (hz : ∀ l, A l z = 0) : z = 0 := by
  by_contra hne
  have hi : PairInvariant A (Submodule.span ℂ {z}) ⊥ := by
    intro l x hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp [hz]
  have he := h _ _ hi
  rw [finrank_span_singleton hne,finrank_bot] at he
  have hn := he (by decide) (by omega)
  simp at hn
  omega

private theorem full_image {r a b : ℕ} {A : PairRep r a b}
    (ha : 0 < a) (h : PairStable A)
    (W : Submodule ℂ (Space b)) (hw : ∀ l x, A l x ∈ W) : W = ⊤ := by
  by_contra hne
  have hl : finrank ℂ W < b := by
    simpa [Space] using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
  have he := h ⊤ W (fun l x _ => hw l x)
  simp only [finrank_top,Space,Module.finrank_pi,Fintype.card_fin] at he
  have hn := he (Nat.add_pos_left ha _) (Nat.add_lt_add_left hl a)
  have hle : (a:ℤ) * finrank ℂ W ≤ (b:ℤ) * a := by
    exact_mod_cast (Nat.mul_le_mul_left a hl.le).trans_eq (Nat.mul_comm a b)
  exact (not_lt_of_ge hle) (sub_neg.mp hn)

def corner (d : Dim m) (f : Space (total d) ≃ₗ[ℂ] Space (total d)) (i : Fin m) :=
  (cut d i).comp (f.toLinearMap.comp (put d i))

variable (hs : 0 < total s) (ht : 0 < total t) (h : PairStable (arrows M))
    (F : Space (total s) ≃ₗ[ℂ] Space (total s))
    (G : Space (total t) ≃ₗ[ℂ] Space (total t))
    (he : ∀ l x, G (arrows M l x) = arrows N l (F x))
include he

theorem relation (i j : Fin m) (x : Space (s i)) :
    G (put t j (arrow M i j x)) = put t j (arrow N i j (corner s F i x)) := by
  have e := he (label m (i,j)) (put s i x)
  rw [apply_pack,apply_pack,cut_put] at e
  exact e

include hs ht h in
theorem source_inj (i : Fin m) : Function.Injective (corner s F i) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  have hx' : corner s F i x = 0 := hx
  change x = 0
  apply put_inj s i
  rw [map_zero]
  apply joint_kernel hs ht h
  intro l
  obtain ⟨⟨k,j⟩,rfl⟩ := (label m).surjective l
  rw [apply_pack]
  by_cases hk : k = i
  · subst k
    rw [cut_put]
    apply G.injective
    rw [relation F G he,hx',map_zero,map_zero,map_zero]
  · rw [cut_put_ne s hk,map_zero,map_zero]

include hs h in
theorem sink_inj (j : Fin m) : Function.Injective (corner t G j) := by
  let p := (put t j).comp (cut t j)
  let q := (G.toLinearMap.comp p) - p.comp (G.toLinearMap.comp p)
  have hp (x : Space (t j)) : p (put t j x) = put t j x := by simp [p]
  have hw : LinearMap.ker q = ⊤ := by
    apply full_image hs h
    intro l x
    obtain ⟨⟨i,k⟩,rfl⟩ := (label m).surjective l
    rw [apply_pack,LinearMap.mem_ker]
    change G (p (put t k (arrow M i k (cut s i x)))) - p (G (p (put t k (arrow M i k (cut s i x))))) = 0
    by_cases hk : j = k
    · subst k
      rw [hp,relation F G he,hp,sub_self]
    · have hz (w : Space (t k)) : p (put t k w) = 0 := by
        unfold p
        rw [LinearMap.comp_apply,cut_put_ne t hk,map_zero]
      rw [hz,map_zero,map_zero,sub_self]
  have eq (x : Space (t j)) : G (put t j x) = put t j (corner t G j x) := by
    have hx : put t j x ∈ LinearMap.ker q := by rw [hw]; trivial
    change G (p (put t j x)) - p (G (p (put t j x))) = 0 at hx
    rw [hp,sub_eq_zero] at hx
    exact hx
  intro x y e
  apply put_inj t j
  apply G.injective
  rw [eq,eq,e]

omit he
def bij {n : ℕ} (f : Module.End ℂ (Space n)) (h : Function.Injective f) :=
  LinearEquiv.ofBijective f ⟨h,LinearMap.injective_iff_surjective.mp h⟩

include hs ht in
theorem reflect_orbit (hM : Stable (data s t).weight (rep (data s t) M))
    (ho : ∃ g : GroupAt (K s t), act (K s t) g (pack M) = pack N) :
    ∃ g : GroupAt (data s t), act (data s t) g M = N := by
  obtain ⟨e⟩ := (complex_orbit_iff_iso _ _ _ _ _).mp ho
  let f : Space (total s) ≃ₗ[ℂ] Space (total s) := e.map (0 : Fin 2)
  let g : Space (total t) ≃ₗ[ℂ] Space (total t) := e.map (1 : Fin 2)
  have eq : ∀ l x, g (arrows M l x) = arrows N l (f x) := e.commutes
  have st := (KroneckerReflectionPairStability.stable_iff (arrows M)).mp (stable_pack hs ht hM)
  apply (complex_orbit_iff_iso _ _ _ _ _).mpr
  refine ⟨{
    map := fun v => Sum.rec (motive := fun v =>
      Space ((data s t).dimension v) ≃ₗ[ℂ] Space ((data s t).dimension v))
      (fun j => bij _ (sink_inj hs st f g eq j))
      (fun i => bij _ (source_inj hs ht st f g eq i)) v,
    commutes := ?_ }⟩
  rintro ⟨j,i⟩ x
  have hh := congrArg (cut t j) (relation f g eq i j x)
  rw [cut_put] at hh
  exact hh
end Reineke.Bipartite
