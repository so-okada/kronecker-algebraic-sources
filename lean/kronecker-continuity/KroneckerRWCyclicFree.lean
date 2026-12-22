import KroneckerRWCyclicSlices
import KroneckerRWSemialgebraicOpen

/-! The Euler characteristic of any invariant relatively open semialgebraic
locus disjoint from the diagonal is divisible by the prime. All intersections
in Mayer–Vietoris are computed inside the same closed model. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace TorusLocalization.Cyclic
open Set TauCeti KingWalterExperiment
attribute [local instance] Classical.decEq Classical.propDecidable
variable {p : ℕ} [Fact p.Prime] {J : Type} {K U : Set (E p J)}

def sweep (c : Cuts p J) (s : Finset (ZMod p)) := ⋃ a ∈ s, shift a ⁻¹' patch c
def orbitOpen (c : Cuts p J) := sweep c Finset.univ

theorem sweep_open (c : Cuts p J) (s : Finset (ZMod p)) : IsOpen (sweep c s) :=
  isOpen_iUnion fun a => isOpen_iUnion fun _ =>
    (piece_open _ _).preimage (continuous_shift a)

theorem orbit_semi (c : Cuts p J) : IsSemialgebraic (orbitOpen c) := by
  simp only [orbitOpen,sweep,Finset.mem_univ,iUnion_true]
  apply IsSemialgebraic.iUnion
  intro a
  exact (piece_semi c.1 c.2.val).preimage_comp (fun z : ZMod p × J => (z.1 + a,z.2))

theorem orbit_inv (c : Cuts p J) : Invariant (orbitOpen c) := by
  intro a x
  simp only [orbitOpen,sweep,mem_iUnion,Finset.mem_univ,mem_preimage,shift_add]
  exact ⟨fun ⟨b,h⟩ => ⟨b+a,h⟩, fun ⟨b,h⟩ => ⟨b-a,by rwa [sub_add_cancel]⟩⟩

theorem sweep_euler (hi : Invariant K) (c : Cuts p J) {z : ℤ}
    (h : TorusLocalization.HasEuler (K ∩ patch c : Set (E p J)) z) (s : Finset (ZMod p)) :
    TorusLocalization.HasEuler (K ∩ sweep c s : Set (E p J)) (s.card * z) := by
  induction s using Finset.induction_on with
  | empty =>
    have he : sweep c ∅ = ∅ := by ext x; simp [sweep]
    rw [he,inter_empty,Finset.card_empty,Nat.cast_zero,zero_mul]
    exact empty_euler _
  | @insert a s ha ih =>
    let V := shift a ⁻¹' patch c
    let e : (K ∩ V : Set (E p J)) ≃ₜ (K ∩ patch c : Set (E p J)) := {
      toFun := fun x => ⟨shift a x.val,(hi a _).mpr x.property.1,x.property.2⟩
      invFun := fun y => ⟨shift (-a) y.val,(hi _ _).mpr y.property.1,by
        change shift a (shift (-a) y.val) ∈ patch c
        simpa [shift_add] using y.property.2⟩
      left_inv := fun x => Subtype.ext (by simp [shift_add])
      right_inv := fun y => Subtype.ext (by simp [shift_add])
      continuous_toFun := ((continuous_shift _).comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := ((continuous_shift _).comp continuous_subtypeVal).subtype_mk _ }
    have eq : sweep c (insert a s) = V ∪ sweep c s := by
      simp [sweep,V]
    have hd : ∀ x ∈ V, x ∉ sweep c s := by
      intro x hx hh
      obtain ⟨b,hb,hx'⟩ := mem_iUnion₂.mp hh
      have he := separated c.1 c.2.property.1 c.2.property.2 x a b hx hx'
      exact ha (he.symm ▸ hb)
    rw [eq,Finset.card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact relative_disjoint_euler ((piece_open _ _).preimage (continuous_shift a)) (sweep_open c s)
      hd (transfer_euler e h) ih

def patches (s : Finset (Cuts p J)) := ⋃ c ∈ s, orbitOpen c

theorem patches_open (s : Finset (Cuts p J)) : IsOpen (patches s) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => sweep_open _ _

theorem patches_semi (s : Finset (Cuts p J)) : IsSemialgebraic (patches s) := by
  have eq : patches s = ⋃ c : ↥s, orbitOpen c.val := by
    ext x
    simp [patches]
  rw [eq]
  exact IsSemialgebraic.iUnion fun c => orbit_semi c.val

theorem patches_inv (s : Finset (Cuts p J)) : Invariant (patches s) := by
  intro a x
  simp only [patches,mem_iUnion]
  exact exists_congr fun c => exists_congr fun _ => orbit_inv c a x

variable [Fintype J]

theorem patch_multiple (hc : IsClosed K) (hK : IsSemialgebraic K) (hi : Invariant K)
    (ho : IsOpen U) (hu : IsSemialgebraic U) (hiu : Invariant U) (c : Cuts p J) :
    ∃ z : ℤ, TorusLocalization.HasEuler (K ∩ U ∩ orbitOpen c : Set (E p J)) (p * z) := by
  obtain ⟨z,h⟩ := open_has_euler hc hK (ho.inter (piece_open c.1 c.2.val))
    (hu.inter (piece_semi _ _))
  rw [← inter_assoc] at h
  refine ⟨z,?_⟩
  have hall := sweep_euler (hi.inter hiu) c h Finset.univ
  rw [Finset.card_univ,ZMod.card] at hall
  exact hall

theorem free_multiple (hc : IsClosed K) (hK : IsSemialgebraic K) (hi : Invariant K)
    (ho : IsOpen U) (hu : IsSemialgebraic U) (hiu : Invariant U)
    (hf : ∀ x ∈ K ∩ U, shift 1 x ≠ x) :
    ∃ z : ℤ, TorusLocalization.HasEuler (K ∩ U : Set (E p J)) (p * z) := by
  have aux (s : Finset (Cuts p J)) :
      ∃ z : ℤ, TorusLocalization.HasEuler (K ∩ U ∩ patches s : Set (E p J)) (p * z) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0,?_⟩
      have he : patches (∅ : Finset (Cuts p J)) = ∅ := by ext x; simp [patches]
      rw [he,inter_empty,mul_zero]
      exact empty_euler _
    | @insert c s _ ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hb⟩ := patch_multiple hc hK hi ho hu hiu c
      obtain ⟨d,hd⟩ := patch_multiple hc hK hi (ho.inter (patches_open s))
        (hu.inter (patches_semi s)) (hiu.inter (patches_inv s)) c
      rw [← inter_assoc K U,inter_assoc (K ∩ U)] at hd
      have eq : patches (insert c s) = patches s ∪ orbitOpen c := by
        simp [patches,union_comm]
      refine ⟨a+b-d,?_⟩
      rw [eq,mul_sub,mul_add]
      exact relative_union_euler (patches_open s) (sweep_open c _) ha hb hd
  have eq : K ∩ U ∩ patches (Finset.univ : Finset (Cuts p J)) = K ∩ U := by
    apply inter_eq_self_of_subset_left
    intro x hx
    obtain ⟨c,h⟩ := patch_cover x (hf x hx)
    exact mem_iUnion₂.mpr ⟨c,Finset.mem_univ _,mem_iUnion₂.mpr
      ⟨0,Finset.mem_univ _,by simpa only [mem_preimage,shift_zero] using h⟩⟩
  have hall := aux Finset.univ
  rw [eq] at hall
  exact hall

end TorusLocalization.Cyclic
