import KroneckerBLMMRFlagSplitArrows

/-!
# A linear chart for arrows preserving a fixed pair

The two diagonal blocks and the off-diagonal block vary jointly.
The assembly map is complex linear, and restricting an assembled
arrow to each of the two summands recovers all three blocks.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {m : ℕ} {R S T : Finset Label} {U : Spaces R}

private theorem blocks_ext {A B : Blocks m S T}
    (h : ∀ j x, offMap A j x = offMap B j x) : A = B := by
  funext j i v
  have he := congrFun (h j (fun k => if k = i then 1 else 0)) v
  simpa [offMap_apply, mul_ite] using he

private theorem offMap_add (A B : Blocks m S T) (j : Fin m) (x : Fibre S true) :
    offMap (A + B) j x = offMap A j x + offMap B j x := by
  funext v
  simp only [offMap_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem offMap_smul (a : ℂ) (A : Blocks m S T) (j : Fin m) (x : Fibre S true) :
    offMap (a • A) j x = a • offMap A j x := by
  funext v
  simp only [offMap_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

namespace Adapted
variable (d : Adapted R S T U)

private theorem assembled_action (p : Blocks m S S × Blocks m T T × Blocks m S T)
    (j : Fin m) (x : Fibre R true) :
    d.e false (offMap (d.assemble p.1 p.2.1 p.2.2) j x) =
      (offMap p.1 j (d.e true x).1,
        offMap p.2.2 j (d.e true x).1 + offMap p.2.1 j (d.e true x).2) :=
  d.assemble_triangular p.1 p.2.1 p.2.2 j x

def assembleLinear (m : ℕ) :
    (Blocks m S S × Blocks m T T × Blocks m S T) →ₗ[ℂ] Blocks m R R where
  toFun p := d.assemble p.1 p.2.1 p.2.2
  map_add' p q := by
    apply blocks_ext
    intro j x
    apply (d.e false).injective
    rw [offMap_add, map_add, d.assembled_action (p + q), d.assembled_action p,
      d.assembled_action q]
    apply Prod.ext
    · exact offMap_add p.1 q.1 j (d.e true x).1
    · change offMap (p.2.2 + q.2.2) j (d.e true x).1 +
          offMap (p.2.1 + q.2.1) j (d.e true x).2 =
        (offMap p.2.2 j (d.e true x).1 + offMap p.2.1 j (d.e true x).2) +
        (offMap q.2.2 j (d.e true x).1 + offMap q.2.1 j (d.e true x).2)
      rw [offMap_add, offMap_add, add_add_add_comm]
  map_smul' a p := by
    apply blocks_ext
    intro j x
    apply (d.e false).injective
    rw [offMap_smul, map_smul, d.assembled_action (a • p), d.assembled_action p]
    apply Prod.ext
    · exact offMap_smul a p.1 j (d.e true x).1
    · change offMap (a • p.2.2) j (d.e true x).1 +
          offMap (a • p.2.1) j (d.e true x).2 =
        a • (offMap p.2.2 j (d.e true x).1 + offMap p.2.1 j (d.e true x).2)
      rw [offMap_smul, offMap_smul, smul_add]

theorem continuous_assemble (m : ℕ) :
    Continuous (fun p : Blocks m S S × Blocks m T T × Blocks m S T =>
      d.assemble p.1 p.2.1 p.2.2) :=
  (d.assembleLinear m).continuous_of_finiteDimensional

theorem assemble_injective (m : ℕ) :
    Function.Injective (fun p : Blocks m S S × Blocks m T T × Blocks m S T =>
      d.assemble p.1 p.2.1 p.2.2) := by
  intro p q hp
  change d.assemble p.1 p.2.1 p.2.2 = d.assemble q.1 q.2.1 q.2.2 at hp
  have h (j : Fin m) (x : Fibre S true) (y : Fibre T true) :
      (offMap p.1 j x, offMap p.2.2 j x + offMap p.2.1 j y) =
      (offMap q.1 j x, offMap q.2.2 j x + offMap q.2.1 j y) := by
    have ha := d.assembled_action p j ((d.e true).symm (x,y))
    have hb := d.assembled_action q j ((d.e true).symm (x,y))
    rw [hp] at ha
    simpa only [LinearEquiv.apply_symm_apply] using ha.symm.trans hb
  refine Prod.ext (blocks_ext ?_) (Prod.ext (blocks_ext ?_) (blocks_ext ?_))
  · intro j x
    exact congrArg Prod.fst (h j x 0)
  · intro j y
    simpa only [map_zero, zero_add] using congrArg Prod.snd (h j 0 y)
  · intro j x
    simpa only [map_zero, add_zero] using congrArg Prod.snd (h j x 0)

theorem isClosedEmbedding_assemble (m : ℕ) :
    Topology.IsClosedEmbedding (fun p : Blocks m S S × Blocks m T T × Blocks m S T =>
      d.assemble p.1 p.2.1 p.2.2) := by
  let f := d.assembleLinear m
  have hi : Function.Injective f := d.assemble_injective m
  let e := (LinearEquiv.ofInjective f hi).toContinuousLinearEquiv.toHomeomorph
  have hc : IsClosed (LinearMap.range f : Set (Blocks m R R)) :=
    (LinearMap.range f).isClosed_of_finiteDimensional
  exact hc.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding

theorem range_assemble (m : ℕ) :
    Set.range (fun p : Blocks m S S × Blocks m T T × Blocks m S T =>
      d.assemble p.1 p.2.1 p.2.2) = {A : Blocks m R R | Invariant A U} := by
  ext A
  constructor
  · rintro ⟨p,rfl⟩
    intro j x hx
    apply (d.sub false _).mpr
    rw [d.assemble_triangular p.1 p.2.1 p.2.2 j x, (d.sub true x).mp hx]
    exact map_zero _
  · intro hi
    obtain ⟨B,C,u,h⟩ := d.triangular hi
    refine ⟨(B,C,u), ?_⟩
    apply blocks_ext
    intro j x
    apply (d.e false).injective
    exact (d.assemble_triangular B C u j x).trans (h j x).symm

end Adapted
end BLMMRPrimitive.Flags
end
