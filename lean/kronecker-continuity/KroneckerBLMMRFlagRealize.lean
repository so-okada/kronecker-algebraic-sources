import KroneckerBLMMRFlagBlockFamily

/-!
# Parametrizing the inverse image of an injective family of factor orbits

Descent along the scalar quotient gives continuity jointly in the base
and the projective coordinate. The inverse image is taken with respect
to the canonical factor map.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace BLMMRPrimitive.Flags.BlockFamily

variable {m n : ℕ} {L R S T : Finset Label} {w : Label → ℚ} {c : ℚ}
    {X : Type} [TopologicalSpace X] (P : BlockFamily m w c S T n X)
    (hw : Decreasing L w) (hg : Generic L w) (ht : Tied L w c S T) (he : S ∪ T = R)

theorem exists_point {U : Spaces R} (d : Adapted R S T U) (hj : jumps U = T)
    (x : X) (y : orbit (nonsplit m w c R T)) (hy : factorMap hw hg ht he y = P.base x) :
    ∃ v : {v : Fin n → ℂ // v ≠ 0}, P.point d hj ht he (x,v) = y := by
  obtain ⟨A,V,e,z,rfl,hk,hz,hn⟩ :=
    factorMap_fibre hw hg ht he y (P.left x) (P.right x) hy
  obtain ⟨v,hv⟩ := (P.bijective x).2
    (extensionClass (P.left x).val (P.right x).val z)
  have hne : v ≠ 0 := by
    intro h0
    rw [h0,map_zero] at hv
    exact hn hv.symm
  refine ⟨⟨v,hne⟩,?_⟩
  apply Quotient.sound
  apply (d.assemble_triangular (P.left x).val (P.right x).val (P.lift v)).iso_of_class
    hz 1 one_ne_zero
  rw [one_smul]
  exact hv

theorem realize (hi : Function.Injective P.base) :
    ∃ g : X × lines n → orbit (nonsplit m w c R T),
      Continuous g ∧ Function.Injective g ∧
      (∀ z, factorMap hw hg ht he (g z) = P.base z.1) ∧
      (∀ x y, factorMap hw hg ht he y = P.base x → ∃ l, g (x,l) = y) := by
  obtain ⟨U,hj,⟨d⟩⟩ := exists_adapted_pair ht.2.2.1 he
  obtain ⟨g,hg',hval⟩ := lines_descend (P.point d hj ht he) (P.continuous_point d hj ht he)
    (fun x v z => (P.point_eq d hj ht he hw hg x v z).mpr)
  have hp (z : X × lines n) : factorMap hw hg ht he (g z) = P.base z.1 := by
    obtain ⟨x,l⟩ := z
    obtain ⟨v,rfl⟩ := (toLines_quotient n).surjective l
    rw [hval]
    exact P.projection d hj ht he hw hg (x,v)
  refine ⟨g,hg',?_,hp,?_⟩
  · rintro ⟨x,l⟩ ⟨y,k⟩ h
    have hxy : x = y := hi ((hp (x,l)).symm.trans
      ((congrArg (factorMap hw hg ht he) h).trans (hp (y,k))))
    subst y
    obtain ⟨v,rfl⟩ := (toLines_quotient n).surjective l
    obtain ⟨z,rfl⟩ := (toLines_quotient n).surjective k
    rw [hval,hval] at h
    exact Prod.ext rfl ((P.point_eq d hj ht he hw hg x v z).mp h)
  · intro x y hy
    obtain ⟨v,hv⟩ := P.exists_point hw hg ht he d hj x y hy
    exact ⟨toLines n v,(hval x v).trans hv⟩

end BLMMRPrimitive.Flags.BlockFamily
end
