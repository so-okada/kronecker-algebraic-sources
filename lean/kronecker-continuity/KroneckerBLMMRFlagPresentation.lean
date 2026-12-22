import KroneckerBLMMRFlagEmptyFactors
import KroneckerBLMMRFlagStandard
import KroneckerBLMMRFlagSplitClass

/-!
# Presentations of the nonsplit locus

A point consists of stable diagonal blocks and a nonzero extension
class in some adapted coordinates. The equivalence is a statement
about matrices before taking any quotient.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace BLMMRPrimitive.Flags

variable {m : ℕ} {L R S T : Finset Label} {w : Label → ℚ} {c : ℚ}
    {U : Spaces R} {d : Adapted R S T U} {A : Blocks m R R}
    {B : Blocks m S S} {C : Blocks m T T} {u : Blocks m S T}

structure Presentation (w : Label → ℚ) (c : ℚ) (S T : Finset Label)
    (A : Blocks m R R) where
  sub : Spaces R
  labels : jumps sub = T
  coords : Adapted R S T sub
  left : Blocks m S S
  right : Blocks m T T
  block : Blocks m S T
  triangular : coords.Triangular A left right block
  stableLeft : SlopeStable w c left
  stableRight : SlopeStable w c right
  nonzero : extensionClass left right block ≠ 0

theorem Presentation.mem (p : Presentation w c S T A) (ht : Tied L w c S T)
    (he : S ∪ T = R) : A ∈ nonsplit m w c R T :=
  ⟨p.sub,p.labels,(p.triangular.stable_iff ht he p.labels).mpr ⟨p.stableLeft,p.stableRight⟩,
    fun hs => p.nonzero (p.triangular.split_iff_zero.mp hs)⟩

theorem nonsplit_iff_presentation (ht : Tied L w c S T) (he : S ∪ T = R) :
    A ∈ nonsplit m w c R T ↔ Nonempty (Presentation w c S T A) := by
  constructor
  · rintro ⟨V,hj,hf,hn⟩
    obtain ⟨e⟩ := adapted_exists ht.2.2.1 he hj
    obtain ⟨D,E,v,h⟩ := e.triangular hf.1.1
    obtain ⟨hb,hc⟩ := (h.stable_iff ht he hj).mp hf
    exact ⟨⟨V,hj,e,D,E,v,h,hb,hc,fun hz => hn (h.split_iff_zero.mpr hz)⟩⟩
  · rintro ⟨p⟩
    exact p.mem ht he

def Adapted.present (d : Adapted R S T U) (hj : jumps U = T)
    (hb : SlopeStable w c B) (hc : SlopeStable w c C) (hu : extensionClass B C u ≠ 0) :
    Presentation w c S T (d.assemble B C u) :=
  ⟨U,hj,d,B,C,u,d.assemble_triangular B C u,hb,hc,hu⟩

theorem nonsplit_nonempty_iff (ht : Tied L w c S T) (he : S ∪ T = R) :
    (nonsplit m w c R T).Nonempty ↔
      ∃ B ∈ locus m w c S, ∃ C ∈ locus m w c T, Nontrivial (ExtensionSpace B C) := by
  constructor
  · rintro ⟨D,hD⟩
    obtain ⟨p⟩ := (nonsplit_iff_presentation ht he).mp hD
    exact ⟨p.left,p.stableLeft,p.right,p.stableRight,⟨_,_,p.nonzero⟩⟩
  · rintro ⟨D,hD,E,hE,hne⟩
    let : Nontrivial (ExtensionSpace D E) := hne
    obtain ⟨x,hx⟩ := exists_ne (0 : ExtensionSpace D E)
    obtain ⟨v,hv⟩ := (LinearMap.range (coboundary D E)).mkQ_surjective x
    have hn : extensionClass D E v ≠ 0 := ne_of_eq_of_ne hv hx
    obtain ⟨V,hj,⟨e⟩⟩ := exists_adapted_pair ht.2.2.1 he
    exact ⟨e.assemble D E v,(e.present hj hD hE hn).mem ht he⟩

end BLMMRPrimitive.Flags
end
