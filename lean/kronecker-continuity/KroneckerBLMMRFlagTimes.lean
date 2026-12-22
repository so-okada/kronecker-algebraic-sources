import KroneckerBLMMRFlagAffine

/-!
# Rational walls

The wall set concerns only equal slopes of disjoint nonempty subsets.
Overlapping labels can interchange even inside a chamber.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

def Tied (L : Finset Label) (w : Label → ℚ) (t : ℚ) (S T : Finset Label) : Prop :=
  S ∈ family L ∧ T ∈ family L ∧ Disjoint S T ∧ slope w t S = slope w t T

structure Generic (L : Finset Label) (w : Label → ℚ) : Prop where
  transverse : ∀ {c S T}, Tied L w c S T → rate S ≠ rate T
  isolated : ∀ {c S T A B}, Tied L w c S T → Tied L w c A B →
    (A = S ∧ B = T) ∨ (A = T ∧ B = S)

variable {L S T : Finset Label} {w : Label → ℚ} {x c y : ℚ}

theorem Tied.flip (h : Tied L w c S T) : Tied L w c T S :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

noncomputable def times (L : Finset Label) (w : Label → ℚ) : Finset ℚ := by
  classical
  exact (((family L ×ˢ family L).image fun p =>
    (mean w p.2 - mean w p.1) / (rate p.1 - rate p.2)).filter fun t =>
      ∃ S T, Tied L w t S T)

theorem Tied.time (h : Tied L w c S T) (hg : Generic L w) : c ∈ times L w := by
  classical
  unfold times
  refine Finset.mem_filter.mpr ⟨?_, S, T, h⟩
  refine Finset.mem_image.mpr ⟨(S,T), Finset.mem_product.mpr ⟨h.1, h.2.1⟩, ?_⟩
  change (mean w T - mean w S) / (rate S - rate T) = c
  rw [div_eq_iff (sub_ne_zero.mpr (hg.transverse h))]
  have he := h.2.2.2
  unfold slope at he
  linarith

theorem mem_times (hg : Generic L w) :
    c ∈ times L w ↔ ∃ S T, Tied L w c S T := by
  classical
  constructor
  · intro h
    unfold times at h
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨S,T,h⟩
    exact h.time hg

theorem regular_ne (hg : Generic L w) (hx : x ∉ times L w)
    (S : Finset Label) (hs : S ∈ family L) (T : Finset Label) (ht : T ∈ family L)
    (hd : Disjoint S T) : slope w x S ≠ slope w x T :=
  fun he => hx ((mem_times hg).mpr ⟨S,T,hs,ht,hd,he⟩)

def Clear (L : Finset Label) (w : Label → ℚ) (x y : ℚ) : Prop :=
  ∀ t ∈ times L w, x < t → t < y → False

/-- On a wall-free open interval a strict comparison at one end
extends to the other end if the latter is a regular value. -/
theorem Clear.forward (h : Clear L w x y) (hg : Generic L w)
    (hxy : x < y) (hy : y ∉ times L w) (hs : S ∈ family L) (ht : T ∈ family L)
    (hd : Disjoint S T) (he : slope w x S < slope w x T) :
    slope w y S < slope w y T := by
  rcases lt_or_gt_of_ne (regular_ne hg hy S hs T ht hd) with hn | hn
  · exact hn
  obtain ⟨t,hx,hy',heq⟩ := slope_intermediate hxy he hn
  exact (h t ((mem_times hg).mpr ⟨S,T,hs,ht,hd,heq⟩) hx hy').elim

theorem Clear.backward (h : Clear L w x y) (hg : Generic L w)
    (hxy : x < y) (hx : x ∉ times L w) (hs : S ∈ family L) (ht : T ∈ family L)
    (hd : Disjoint S T) (he : slope w y S < slope w y T) :
    slope w x S < slope w x T := by
  rcases lt_or_gt_of_ne (regular_ne hg hx S hs T ht hd) with hn | hn
  · exact hn
  obtain ⟨t,hx',hy,heq⟩ := slope_intermediate hxy hn he
  exact (h t ((mem_times hg).mpr ⟨T,S,ht,hs,hd.symm,heq⟩) hx' hy).elim

end BLMMRPrimitive.Flags
