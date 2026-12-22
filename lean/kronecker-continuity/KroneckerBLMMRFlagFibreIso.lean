import KroneckerBLMMRFlagPresentation
import KroneckerBLMMRFlagIsoDiagonal
import KroneckerBLMMRFlagIsoWall
import KroneckerBLMMRFlagScalarClass
import KroneckerBLMMRFlagShearIso

/-!
# Filtered isomorphisms of nonsplit extensions

At a transverse wall an isomorphism must preserve the distinguished
pair. It therefore induces isomorphisms of the two factors. For fixed
factor matrices, the two diagonal automorphisms are scalar. The ratio
of these scalars identifies the two nonzero extension classes.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace BLMMRPrimitive.Flags

variable {m : ℕ} {L R S T : Finset Label} {w : Label → ℚ} {c : ℚ}
    {A A' : Blocks m R R}

theorem Presentation.sub_preserved (hw : Decreasing L w) (hg : Generic L w)
    (ht : Tied L w c S T) (he : S ∪ T = R)
    (p : Presentation w c S T A) (q : Presentation w c S T A')
    (g : ∀ t, Fibre R t ≃ₗ[ℂ] Fibre R t)
    (hf : ∀ t i x, g t x ∈ stepSpace R t i ↔ x ∈ stepSpace R t i)
    (ha : ∀ j x, g false (arrowMap A j x) = arrowMap A' j (g true x)) :
    ∀ t x, g t x ∈ q.sub t ↔ x ∈ p.sub t := by
  subst R
  have hm := p.mem ht rfl
  rw [← changed_eq_nonsplit m hw hg ht] at hm
  have hp := p.triangular.wall ht rfl p.labels
  have hq := q.triangular.wall ht rfl q.labels
  have h := (unique_changed_subobject hw hg ht (hg.transverse ht) hm).1.unique
    (hq.comap g hf ha) hp
  intro t x
  change x ∈ (q.sub t).comap (g t).toLinearMap ↔ _
  rw [show (q.sub t).comap (g t).toLinearMap = p.sub t from congrFun h t]

theorem Presentation.factors_iso (hw : Decreasing L w) (hg : Generic L w)
    (ht : Tied L w c S T) (he : S ∪ T = R)
    (p : Presentation w c S T A) (q : Presentation w c S T A') (hi : FilteredIso A A') :
    FilteredIso p.left q.left ∧ FilteredIso p.right q.right := by
  obtain ⟨g,hf,ha⟩ := hi
  exact p.triangular.diagonal_iso q.triangular g hf
    (p.sub_preserved hw hg ht he q g hf ha) ha

variable {U V : Spaces R} {d : Adapted R S T U} {e : Adapted R S T V}
    {B : Blocks m S S} {C : Blocks m T T} {u v : Blocks m S T}

theorem Adapted.Triangular.iso_iff_scalar (h : d.Triangular A B C u)
    (h' : e.Triangular A' B C v) (hw : Decreasing L w) (hg : Generic L w)
    (ht : Tied L w c S T) (he : S ∪ T = R) (hj : jumps U = T) (hk : jumps V = T)
    (hb : SlopeStable w c B) (hc : SlopeStable w c C)
    (hu : extensionClass B C u ≠ 0) (hv : extensionClass B C v ≠ 0) :
    FilteredIso A A' ↔ ∃ r : ℂ, r ≠ 0 ∧ extensionClass B C u = r • extensionClass B C v := by
  constructor
  · rintro ⟨g,hf,ha⟩
    let p : Presentation w c S T A := ⟨U,hj,d,B,C,u,h,hb,hc,hu⟩
    let q : Presentation w c S T A' := ⟨V,hk,e,B,C,v,h',hb,hc,hv⟩
    obtain ⟨F,h₁,h₂,h₃⟩ := h.intertwine h' g hf (p.sub_preserved hw hg ht he q g hf ha) ha
    obtain ⟨θ,hθ⟩ := common_parameter (m := m) hw c (slope w c S)
    have hB := (hθ S ht.1 rfl B).mpr hb
    have hC := (hθ T ht.2.1 ht.2.2.2.symm C).mpr hc
    exact F.class_scalar (mem_family.mp ht.1).2 (mem_family.mp ht.2.1).2 hB hC h₁ h₂ h₃
  · rintro ⟨r,hr,heq⟩
    exact h.iso_of_class h' r hr heq

theorem Adapted.Triangular.iso_iff_line (h : d.Triangular A B C u)
    (h' : e.Triangular A' B C v) (hw : Decreasing L w) (hg : Generic L w)
    (ht : Tied L w c S T) (he : S ∪ T = R) (hj : jumps U = T) (hk : jumps V = T)
    (hb : SlopeStable w c B) (hc : SlopeStable w c C)
    (hu : extensionClass B C u ≠ 0) (hv : extensionClass B C v ≠ 0) :
    FilteredIso A A' ↔ Projectivization.mk ℂ (extensionClass B C u) hu =
      Projectivization.mk ℂ (extensionClass B C v) hv := by
  rw [h.iso_iff_scalar h' hw hg ht he hj hk hb hc hu hv,Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨r,_,hr⟩
    exact ⟨r,hr.symm⟩
  · rintro ⟨r,hr⟩
    refine ⟨r,?_,hr.symm⟩
    intro hz
    rw [hz,zero_smul] at hr
    exact hu hr.symm

end BLMMRPrimitive.Flags
end
