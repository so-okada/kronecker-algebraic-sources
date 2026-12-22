import KroneckerRWCyclicSheets
import KroneckerRWGradedModuli

/-! For any dimension vector on the two base vertices and any character,
the normalized stable bipartite supports, with the projected partitions
unspecified, are indexed by a residue and a normalized Kronecker support. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace TorusLocalization
open KroneckerAbelianCover KroneckerFiniteSupportInducedQuiver
open KroneckerTypedQuiverMaps
attribute [local instance] Classical.decEq Classical.propDecidable

variable {m : ℕ} [NeZero m]

def sheetHomeomorph (θ : Fin 2 → ℤ) (r : Fin m) (d : Fin 2 × ℤ →₀ ℕ) :
    gradedSpace (bi m) diff (θ ∘ side) (d.mapDomain (liftV r)) ≃ₜ
    gradedSpace (kr m) color θ d :=
  transport (kr m) color θ (bi m) diff (θ ∘ side) (sheet r)
    (vertex_inj r) (arrow_inj r) (sheet_full r)
    (fun v => congrArg θ (congrArg Prod.fst (forget_lift r v))) d

theorem sheet_chi (θ : Fin 2 → ℤ) (r : Fin m) (d : Fin 2 × ℤ →₀ ℕ) :
    chi (gradedDatum (bi m) diff (θ ∘ side) (d.mapDomain (liftV r))) =
    chi (gradedDatum (kr m) color θ d) :=
  chi_eq (sheetHomeomorph θ r d)

def AllSheets (m : ℕ) [NeZero m] (θ : Fin 2 → ℤ) (δ : Fin 2 → ℕ) :=
  {d : Vertex m × ℤ →₀ ℕ //
    Normal d ∧ (∀ v, d.mapDomain (side ∘ Prod.fst) v = δ v) ∧
    Nonempty (gradedSpace (bi m) diff (θ ∘ side) d)}

variable {θ : Fin 2 → ℤ} {δ : Fin 2 → ℕ}

theorem single_residue (i : AllSheets m θ δ) :
    ∃! r, ∀ v ∈ i.val.support, residue v = r := by
  obtain ⟨u,hu,_⟩ := i.property.1.1
  refine ⟨residue u, ?_, fun r hr => (hr u hu).symm⟩
  intro v hv
  exact constant_label (bi m) diff (θ ∘ side) i.property.2.2 residue residue_arrow
    ⟨v,hv⟩ ⟨u,hu⟩

theorem project_push (r : Fin m) (d : Fin 2 × ℤ →₀ ℕ) :
    (d.mapDomain (liftV r)).mapDomain (side ∘ Prod.fst) = d.mapDomain Prod.fst := by
  rw [← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_congr rfl (fun v _ => congrArg Prod.fst (forget_lift r v))

theorem normal_lift (r : Fin m) (d : Fin 2 × ℤ →₀ ℕ) :
    Normal (d.mapDomain (liftV r)) ↔ Normal d :=
  normal_push_iff d (liftV r) (vertex_inj r) (fun _ => rfl)

def toSheets (p : Fin m × Index (kr m) color θ δ) : AllSheets m θ δ :=
  ⟨p.2.val.mapDomain (liftV p.1), (normal_lift p.1 _).mpr p.2.property.1,
    by rw [project_push]; exact p.2.property.2.1,
    p.2.property.2.2.map (sheetHomeomorph θ p.1 p.2.val).symm⟩

theorem forget_push (r : Fin m) (d : Fin 2 × ℤ →₀ ℕ) :
    (d.mapDomain (liftV r)).mapDomain forgetV = d := by
  rw [← Finsupp.mapDomain_comp, show forgetV ∘ liftV r = id from funext (forget_lift r),
    Finsupp.mapDomain_id]

theorem push_forget (r : Fin m) (d : Vertex m × ℤ →₀ ℕ)
    (hr : ∀ v ∈ d.support, residue v = r) :
    (d.mapDomain forgetV).mapDomain (liftV r) = d := by
  rw [← Finsupp.mapDomain_comp]
  refine (Finsupp.mapDomain_congr (g := id) rfl ?_).trans Finsupp.mapDomain_id
  intro v hv
  rw [Function.comp_apply, ← hr v hv]
  exact lift_forget v

theorem toSheets_bijective :
    Function.Bijective (toSheets (m := m) (θ := θ) (δ := δ)) := by
  constructor
  · rintro ⟨r,i⟩ ⟨s,j⟩ h
    have he : i.val.mapDomain (liftV r) = j.val.mapDomain (liftV s) :=
      congrArg Subtype.val h
    have hd : i.val = j.val := by
      rw [← forget_push r i.val, he, forget_push]
    have hr : r = s := by
      obtain ⟨v,hv,_⟩ := i.property.1.1
      have hu : liftV r v ∈ (i.val.mapDomain (liftV r)).support := by
        rw [Finsupp.mapDomain_support_of_injective (show Function.Injective (liftV r) from vertex_inj r)]
        exact Finset.mem_image_of_mem _ hv
      rw [he] at hu
      obtain ⟨u,_,heq⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
      exact (residue_lift r v).symm.trans ((congrArg residue heq.symm).trans (residue_lift s u))
    exact Prod.ext hr (Subtype.ext hd)
  · intro i
    obtain ⟨r,hr,_⟩ := single_residue i
    let d := i.val.mapDomain forgetV
    have he : d.mapDomain (liftV r) = i.val := push_forget r i.val hr
    have hn : Normal d := (normal_lift r d).mp (he.symm ▸ i.property.1)
    have hp : ∀ v, d.mapDomain Prod.fst v = δ v := by
      rw [← project_push r d, he]
      exact i.property.2.1
    have hs : Nonempty (gradedSpace (kr m) color θ d) := by
      apply Nonempty.map (sheetHomeomorph θ r d)
      rw [he]
      exact i.property.2.2
    exact ⟨(r, ⟨d,hn,hp,hs⟩), Subtype.ext he⟩

def sheetEquiv (m : ℕ) [NeZero m] (θ : Fin 2 → ℤ) (δ : Fin 2 → ℕ) :
    Fin m × Index (kr m) color θ δ ≃ AllSheets m θ δ :=
  Equiv.ofBijective toSheets toSheets_bijective

end TorusLocalization
