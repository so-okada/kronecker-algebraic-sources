import KroneckerWeistLocalizationBasic
import KroneckerWeistLocalizationPotentials

/-! A lift of an occupied word support factors through a unique normalized
graded dimension vector. The proof only uses stability on the word support.
No stability condition is imposed on the intermediate dimension vectors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WeistLocalization
open KroneckerPublishedModuli KroneckerSupportDimensionPushforward
open KroneckerAbelianCover TorusLocalization
attribute [local instance] Classical.decEq Classical.propDecidable

private theorem mem_push {V W : Type} (d : V →₀ ℕ) (f : V → W)
    (v : V) (hv : d v ≠ 0) : f v ∈ (d.mapDomain f).support := by
  have h : Finsupp.single v 1 ≤ d := by
    intro u
    by_cases he : v = u
    · subst u
      rw [Finsupp.single_eq_same]
      exact Nat.pos_of_ne_zero hv
    · rw [Finsupp.single_apply, ite_eq_right (Ne.symm he)]
      exact Nat.zero_le _
  have hh := (Finsupp.mapDomain_mono (f := f) h) (f v)
  rw [Finsupp.mapDomain_single,Finsupp.single_eq_same] at hh
  exact Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hh)

private theorem diff_constant (T : Datum) (hp : ∀ v, 0 < T.dimension v)
    (hs : Nonempty (canonical T)) {C : Type} (k : T.V → C)
    (hk : ∀ e, k (T.source e) = k (T.target e)) (x y : T.V) : k x = k y := by
  obtain ⟨R,hR⟩ := (KroneckerCanonicalStableOrbit.space_nonempty_iff T.source T.target
    T.dimension T.weight).mp hs
  let Q : TypedQuiver := ⟨T.V,T.A,T.source,T.target⟩
  obtain ⟨p⟩ := @KroneckerStableSupportTypedConnectivity.finite_stable_walk_connected
    Q T.vertices T.dimension R T.weight hR hp x y
  induction p with
  | nil => rfl
  | forward e _ ih => exact (hk e).trans ih
  | backward e _ ih => exact (hk e).symm.trans ih

variable {B D : Datum}

theorem top_constant (q : Active B) {C : Type} (l : (top q).V → C)
    (hl : ∀ e, l ((top q).source e) = l ((top q).target e)) (u v : (top q).V) :
    l u = l v :=
  diff_constant (top q) (fun x => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp x.property))
    q.property.2 l hl u v

section
variable {P : Painting B D} {w : D.A → ℤ} {q : Active B} {i j : Grade D w}

private theorem Lift.flat_push (f : Lift (P.up w i) q) :
    (dim (top q)).mapDomain (fun x => (f.v x).val) = i.val := by
  have h := congrArg (Finsupp.mapDomain (fun x : (child D w i).V => x.val)) f.push
  rw [← Finsupp.mapDomain_comp] at h
  exact h.trans (extend_vector i.val)

def Lift.down (f : Lift (P.up w i) q) : Lift P q where
  v x := (f.v x).val.1
  a e := (f.a e).val.1
  side := f.side
  color := f.color
  source e := congrArg (fun v : (child D w i).V => v.val.1) (f.source e)
  target e := congrArg (fun v : (child D w i).V => v.val.1) (f.target e)
  push := by
    have h := congrArg (Finsupp.mapDomain Prod.fst) f.flat_push
    rw [← Finsupp.mapDomain_comp] at h
    exact h.trans (Finsupp.ext i.property.2)

private theorem Lift.zero_degree (f : Lift (P.up w i) q) :
    ∃ x, (f.v x).val.2 = 0 := by
  obtain ⟨u,hu,hz⟩ := i.property.1.1
  rw [← f.flat_push] at hu
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
  exact ⟨x,(congrArg Prod.snd hx).trans hz⟩

private theorem Lift.degree_step (f : Lift (P.up w i) q) (e : (top q).A) :
    (f.v ((top q).target e)).val.2 = (f.v ((top q).source e)).val.2 + w (f.down.a e) := by
  rw [← f.target,← f.source]
  rfl

/-- The difference of the two degree functions is constant on the connected
word support. Normalization at the two possibly different minima forces zero. -/
private theorem Lift.same_vertices (f : Lift (P.up w i) q) (g : Lift (P.up w j) q)
    (h : f.down = g.down) (x : (top q).V) : (f.v x).val = (g.v x).val := by
  refine Prod.ext (congrArg (fun l : Lift P q => l.v x) h) ?_
  let l (v : (top q).V) := (f.v v).val.2 - (g.v v).val.2
  have step (e : (top q).A) : l ((top q).source e) = l ((top q).target e) := by
    unfold l
    rw [f.degree_step,g.degree_step,h,add_sub_add_right_eq_sub]
  obtain ⟨u,hu⟩ := f.zero_degree
  obtain ⟨v,hv⟩ := g.zero_degree
  have h₁ := top_constant q l step x u
  have h₂ := top_constant q l step x v
  have hn := i.property.1.2 _ (f.v v).property
  have hm := j.property.1.2 _ (g.v u).property
  unfold l at h₁ h₂
  omega

private theorem Lift.same_grade (f : Lift (P.up w i) q) (g : Lift (P.up w j) q)
    (h : f.down = g.down) : i = j := by
  apply Subtype.ext
  rw [← f.flat_push,← g.flat_push]
  exact Finsupp.mapDomain_congr rfl (fun x _ => f.same_vertices g h x)

end

theorem lift_subsingleton (P : Painting B D) (w : D.A → ℤ) (q : Active B)
    (hf : Subsingleton (Lift P q)) (i : Grade D w) : Subsingleton (Lift (P.up w i) q) := by
  constructor
  intro f g
  have h := hf.elim f.down g.down
  have hv (x : (top q).V) : f.v x = g.v x := Subtype.ext (f.same_vertices g h x)
  refine Lift.ext (funext hv) ?_
  funext e
  apply Subtype.ext
  refine Prod.ext (congrArg (fun l : Lift P q => l.a e) h) ?_
  have hs := (f.source e).trans ((hv _).trans (g.source e).symm)
  exact congrArg (fun x : (child D w i).V => x.val.2) hs

private theorem top_nonempty (q : Active B) (hb : Nonzero B) : Nonempty (top q).V := by
  have h : q.val.out ≠ 0 := by
    intro he
    apply hb
    funext v
    have hv := q.property.1 v
    rw [he,Finsupp.mapDomain_zero] at hv
    exact hv.symm
  obtain ⟨u,hu⟩ := Finsupp.support_nonempty_iff.mpr h
  exact ⟨⟨u,hu⟩⟩

/-- Pull the weighting to the word support, integrate there and subtract
its minimum. Push forward dimensions along the resulting vertex map. -/
theorem partition (P : Painting B D) (w : D.A → ℤ) (q : Active B)
    (hf : Subsingleton (Lift P q)) (hb : Nonzero B) (f : Lift P q) :
    ∃! i : Grade D w, Nonempty (Lift (P.up w i) q) := by
  obtain ⟨n,hn⟩ := word_exact B q.val.out (w ∘ f.a)
  let := top_nonempty q hb
  obtain ⟨u,_,hmin⟩ := Finset.exists_min_image Finset.univ n Finset.univ_nonempty
  let v (x : (top q).V) : D.V × ℤ := (f.v x, n x - n u)
  let d := (dim (top q)).mapDomain v
  have hm (x : (top q).V) : v x ∈ d.support :=
    mem_push (dim (top q)) v x (show q.val.out x.val ≠ 0 from Finsupp.mem_support_iff.mp x.property)
  have normal : Normal d := by
    refine ⟨⟨v u,hm u,sub_self _⟩,?_⟩
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
    exact sub_nonneg.mpr (hmin x (Finset.mem_univ x))
  have push : d.mapDomain Prod.fst = dim D := by
    unfold d
    rw [← Finsupp.mapDomain_comp]
    exact f.push
  let i : Grade D w := ⟨d,normal,fun y => DFunLike.congr_fun push y⟩
  let a (e : (top q).A) : D.A × ℤ := (f.a e,n ((top q).source e) - n u)
  have hs (e : (top q).A) :
      (cover (quiv D) w).source (a e) = v ((top q).source e) :=
    Prod.ext (f.source e) rfl
  have ht (e : (top q).A) :
      (cover (quiv D) w).target (a e) = v ((top q).target e) := by
    refine Prod.ext (f.target e) ?_
    change n ((top q).source e) - n u + w (f.a e) = n ((top q).target e) - n u
    have he : n ((top q).target e) = n ((top q).source e) + w (f.a e) := hn e
    rw [he]
    omega
  let F : Lift (P.up w i) q := {
    v x := ⟨v x,hm x⟩
    a e := ⟨a e,by rw [hs]; exact hm _,by rw [ht]; exact hm _⟩
    side := f.side
    color := f.color
    source e := Subtype.ext (hs e)
    target e := Subtype.ext (ht e)
    push := by
      apply Finsupp.mapDomain_injective
        (show Function.Injective (fun x : (child D w i).V => x.val) from Subtype.val_injective)
      rw [← Finsupp.mapDomain_comp]
      exact (extend_vector i.val).symm }
  refine ⟨i,⟨F⟩,?_⟩
  rintro j ⟨g⟩
  exact g.same_grade F (hf.elim g.down F.down)

end WeistLocalization
