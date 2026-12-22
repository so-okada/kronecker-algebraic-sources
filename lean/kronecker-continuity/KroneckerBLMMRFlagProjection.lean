import KroneckerBLMMRFlagFibreIso
import KroneckerBLMMRFlagRebase

/-!
# The projection to the pair of stable factors

Choose coordinates on a representative. Uniqueness of the subobject
and the two diagonal isomorphisms make the resulting pair independent
of both choices. Over a fixed pair of orbits we can use the prescribed
representatives of both factors.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace BLMMRPrimitive.Flags

variable {m : ℕ} {L R S T : Finset Label} {w : Label → ℚ} {c : ℚ}
    {A A' : Blocks m R R}

def Presentation.base (p : Presentation w c S T A) :
    orbit (locus m w c S) × orbit (locus m w c T) :=
  (Quotient.mk (orbitRel (locus m w c S)) ⟨p.left,p.stableLeft⟩,Quotient.mk (orbitRel (locus m w c T)) ⟨p.right,p.stableRight⟩)

variable (hw : Decreasing L w) (hg : Generic L w) (ht : Tied L w c S T) (he : S ∪ T = R)

include hw hg ht he in
theorem Presentation.base_eq (p : Presentation w c S T A) (q : Presentation w c S T A')
    (hi : FilteredIso A A') : p.base = q.base := by
  obtain ⟨hb,hc⟩ := p.factors_iso hw hg ht he q hi
  unfold Presentation.base
  apply Prod.ext
  · exact Quotient.sound hb
  · exact Quotient.sound hc

private def chooseFactors (ht : Tied L w c S T) (he : S ∪ T = R)
    (x : nonsplit m w c R T) : Presentation w c S T x.val :=
  Classical.choice ((nonsplit_iff_presentation ht he).mp x.property)

def factorMap (hw : Decreasing L w) (hg : Generic L w) (ht : Tied L w c S T) (he : S ∪ T = R) :
    orbit (nonsplit m w c R T) → orbit (locus m w c S) × orbit (locus m w c T) := by
  change Quotient (orbitRel (nonsplit m w c R T)) → _
  refine Quotient.lift (fun x => (chooseFactors ht he x).base) ?_
  intro x y h
  exact Presentation.base_eq hw hg ht he _ _ h

theorem factorMap_mk (p : Presentation w c S T A) (ha : A ∈ nonsplit m w c R T) :
    factorMap hw hg ht he (Quotient.mk (orbitRel (nonsplit m w c R T)) ⟨A,ha⟩) = p.base := by
  exact Presentation.base_eq hw hg ht he (chooseFactors ht he ⟨A,ha⟩) p
    ⟨fun _ => LinearEquiv.refl ℂ _,fun _ _ _ => Iff.rfl,fun _ _ => rfl⟩

theorem factorMap_fibre (x : orbit (nonsplit m w c R T))
    (B : locus m w c S) (C : locus m w c T)
    (hx : factorMap hw hg ht he x = (Quotient.mk (orbitRel (locus m w c S)) B,Quotient.mk (orbitRel (locus m w c T)) C)) :
    ∃ (A : nonsplit m w c R T) (U : Spaces R) (d : Adapted R S T U) (v : Blocks m S T),
      x = Quotient.mk (orbitRel (nonsplit m w c R T)) A ∧ jumps U = T ∧ d.Triangular A.val B.val C.val v ∧
      extensionClass B.val C.val v ≠ 0 := by
  change Quotient (orbitRel (nonsplit m w c R T)) at x
  revert hx
  refine Quotient.inductionOn x ?_
  intro A hx
  let p := chooseFactors ht he A
  rw [factorMap_mk hw hg ht he p A.property] at hx
  have hb : FilteredIso p.left B.val := Quotient.exact (congrArg Prod.fst hx)
  have hc : FilteredIso p.right C.val := Quotient.exact (congrArg Prod.snd hx)
  obtain ⟨d,v,hv,hn⟩ := p.rebase hb hc
  exact ⟨A,p.sub,d,v,rfl,p.labels,hv,hn⟩

end BLMMRPrimitive.Flags
end
