import KroneckerBLMMRFlagStart
import KroneckerBLMMRFlagTimes
import KroneckerBLMMRFlagIntervals
import KroneckerBLMMRFlagWall

/-!
# From local Euler decompositions to an ordered product

The input describes values on chambers and two changed loci at a single
crossing. It contains no list of factors, no operator identity and no
hypothesis about the grading counts.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

/-- Extend Euler numbers by zero off the family of nonempty subsets of L.
Only regular endpoints enter, so values at the crossing itself are irrelevant. -/
structure ChamberLaw (m : ℕ) (L : Finset Label) (w : Label → ℚ)
    (X : ℚ → Vec Label) : Prop where
  constant : ∀ x y, x < y → x ∉ times L w → y ∉ times L w →
    Clear L w x y → X x = X y
  crossing : ∀ x c y S T, x < c → c < y → x ∉ times L w → y ∉ times L w →
    Clear L w x c → Clear L w c y → Tied L w c S T → rate T < rate S →
    (∀ R, R ≠ S ∪ T → X y R = X x R) ∧
      LocalLoci m S T (X x (S ∪ T)) (X y (S ∪ T)) (X x S) (X x T)

structure Chamber (L : Finset Label) (w : Label → ℚ) (x : ℚ)
    (l : List (Finset Label)) : Prop where
  nodup : l.Nodup
  mem : ∀ R, R ∈ l ↔ R ∈ family L
  order : InOrder (slope w x) l

variable {m r s : ℕ} {L S T : Finset Label} {w : Label → ℚ}
  {x c y : ℚ} {l k : List (Finset Label)} {X : ℚ → Vec Label}

theorem chamber_exists (hg : Generic L w) (hx : x ∉ times L w) :
    ∃ l, Chamber L w x l := by
  obtain ⟨l, hn, hm, ho⟩ := ordered_exists (family L) (slope w x) (regular_ne hg hx)
  exact ⟨l, hn, hm, ho⟩

private theorem ordered_forward (hg : Generic L w) (hxy : x < y) (hy : y ∉ times L w)
    (hc : Clear L w x y) (hm : ∀ R ∈ l, R ∈ family L) (ho : InOrder (slope w x) l) :
    InOrder (slope w y) l := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons A l ih =>
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp ho
    have hl : ∀ R ∈ l, R ∈ family L := fun R hr => hm R (List.mem_cons_of_mem A hr)
    refine List.pairwise_cons.mpr ⟨?_, ih hl ht⟩
    intro B hb hd
    exact hc.forward hg hxy hy (hl B hb) (hm A List.mem_cons_self) hd.symm (hh B hb hd)

private theorem simple_of_tie (hg : Generic L w) (hx : x ∉ times L w)
    (hy : y ∉ times L w) (hxc : x < c) (hcy : c < y)
    (h₁ : Clear L w x c) (h₂ : Clear L w c y)
    (h : Tied L w c S T) (hr : rate T < rate S) :
    SimpleWall (family L) (slope w x) (slope w y) (slope w c) S T := by
  obtain ⟨hs, hn⟩ := mem_family.mp h.1
  obtain ⟨ht, hn'⟩ := mem_family.mp h.2.1
  have hu := slope_union h.2.2.1 hn hn' h.2.2.2
  have hmem : S ∪ T ∈ family L := mem_family.mpr
    ⟨Finset.union_subset hs ht, hn.mono Finset.subset_union_left⟩
  refine ⟨h.1, h.2.1, hmem, h.2.2.1, hn, hn', hu, h.2.2.2.symm.trans hu,
    ?_, ?_, slope_turn hxc hcy h.2.2.2 hr⟩
  · intro A ha B hb hd he
    exact hg.isolated h (show Tied L w c A B from ⟨ha,hb,hd,he⟩)
  · intro A ha B hb hd he
    exact ⟨h₁.backward hg hxc hx ha hb hd he, h₂.forward hg hcy hy ha hb hd he⟩

theorem sweep_across (r s : ℕ) (hg : Generic L w) (hc : ChamberLaw m L w X)
    (hx : x ∉ times L w) (hy : y ∉ times L w) (hxc : x < c) (hcy : c < y)
    (h₁ : Clear L w x c) (h₂ : Clear L w c y)
    (h : Tied L w c S T) (hr : rate T < rate S)
    (hl : Chamber L w x l) (hk : Chamber L w y k) :
    (kronecker m r s).Sweep (X x) l (X y) k := by
  let D := kronecker m r s
  have wall := simple_of_tie hg hx hy hxc hcy h₁ h₂ h hr
  obtain ⟨p,q,hn,hn',hm,hm',ho,ho'⟩ := wall.arrange
  have hp : S ∪ T ∉ p := by
    have hnd := (List.nodup_append.mp hn).1
    intro hmem
    exact (List.nodup_append.mp hnd).2.2 _ hmem _ List.mem_cons_self rfl
  have hq : S ∪ T ∉ q := by
    intro hmem
    exact (List.nodup_append.mp hn).2.2 _ (List.mem_append.mpr (.inr List.mem_cons_self))
      _ hmem rfl
  obtain ⟨he,hL⟩ := hc.crossing x c y S T hxc hcy hx hy h₁ h₂ h hr
  have step := cross_of_loci m r s (X x) (X y) p q wall.dis wall.neS wall.neT
    (rate_distinct_sizes hr.ne') he hp hq hL
  have left := sweep_order D (X x) hl.nodup hn
    (fun R => (hl.mem R).trans (hm R).symm) hl.order ho
  have right := sweep_order D (X y) hn' hk.nodup
    (fun R => (hm' R).trans (hk.mem R).symm) ho' hk.order
  exact (left.trans step).trans right

/-- Equation (12) between arbitrary regular parameters, retaining all
zero factors. The two endpoint lists can be chosen independently. -/
theorem chamber_sweep (r s : ℕ) (hg : Generic L w) (hc : ChamberLaw m L w X)
    (hxy : x < y) (hx : x ∉ times L w) (hy : y ∉ times L w)
    (hl : Chamber L w x l) (hk : Chamber L w y k) :
    (kronecker m r s).Sweep (X x) l (X y) k := by
  let D := kronecker m r s
  let P := fun u v : ℚ => u ∉ times L w → v ∉ times L w →
    ∀ l k, Chamber L w u l → Chamber L w v k → D.Sweep (X u) l (X v) k
  suffices h : P x y from h hx hy l k hl hk
  refine interval_chain (times L w)
    (fun u v => u ∉ times L w ∧ v ∉ times L w ∧ P u v) ?_ ?_ x y hxy hx hy |>.2.2
  · intro u v z huv hvz
    obtain ⟨j, hj⟩ := chamber_exists hg huv.2.1
    refine ⟨huv.1, hvz.2.1, ?_⟩
    intro hu hz a b ha hb
    exact (huv.2.2 hu huv.2.1 a j ha hj).trans (hvz.2.2 hvz.1 hz j b hj hb)
  · intro u v huv hu hv one
    refine ⟨hu, hv, ?_⟩
    intro _ _ a b ha hb
    by_cases h : ∃ t ∈ times L w, u < t ∧ t < v
    · obtain ⟨t,ht,hu',hv'⟩ := h
      have h₁ : Clear L w u t := by
        intro d hd hud hdt
        exact hdt.ne (one d hd hud (hdt.trans hv') t ht hu' hv')
      have h₂ : Clear L w t v := by
        intro d hd htd hdv
        exact htd.ne (one t ht hu' hv' d hd (hu'.trans htd) hdv)
      obtain ⟨A,B,tie⟩ := (mem_times hg).mp ht
      rcases lt_or_gt_of_ne (hg.transverse tie) with hr | hr
      · exact sweep_across r s hg hc hu hv hu' hv' h₁ h₂ tie.flip hr ha hb
      · exact sweep_across r s hg hc hu hv hu' hv' h₁ h₂ tie hr ha hb
    · have clear : Clear L w u v := fun t ht ht₁ ht₂ => h ⟨t,ht,ht₁,ht₂⟩
      have ho := ordered_forward hg huv hv clear (fun R hr => (ha.mem R).mp hr) ha.order
      rw [hc.constant u v huv hu hv clear]
      exact sweep_order D (X v) ha.nodup hb.nodup
        (fun R => (ha.mem R).trans (hb.mem R).symm) ho hb.order

end BLMMRPrimitive.Flags
